//! Checked ordinal access to an append-only synthesis provenance DAG.

#[derive(Clone, Copy)]
#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Atom {
    Zero,
    Argument,
    Environment(usize),
}

#[derive(Clone, Copy)]
pub enum Node {
    Empty,
    Atom(Atom),
    Sum(usize, usize),
    Product(usize, usize),
}

#[derive(Clone, Copy)]
struct Row {
    node: Node,
    count: u128,
}

pub struct Index {
    rows: Vec<Row>,
}

#[derive(Clone, Copy)]
pub struct ReadLimits {
    pub depth: usize,
    pub visits: usize,
    pub tokens: usize,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Token {
    Atom(Atom),
    Add,
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Read {
    Done,
    Witness {
        prefix: Vec<Token>,
        next: u128,
        visited: usize,
    },
}

#[cfg_attr(test, derive(Debug, PartialEq, Eq))]
pub enum Error {
    InvalidNode,
    InvalidEnvironment,
    NodeLimit,
    CountLimit,
    DepthLimit,
    VisitLimit,
    TokenLimit,
}

const MAX_CELLS: usize = isize::MAX as usize / 128;
const MAX_DEPTH: usize = 128;

fn child_counts(rows: &[Row], left: usize, right: usize) -> Result<(u128, u128), Error> {
    if left >= rows.len() || right >= rows.len() {
        return Err(Error::InvalidNode);
    }
    Ok((rows[left].count, rows[right].count))
}

fn node_count(rows: &[Row], node: Node, slots: usize, count_limit: u128) -> Result<u128, Error> {
    match node {
        Node::Empty => Ok(0),
        Node::Atom(atom) => {
            if let Atom::Environment(index) = atom {
                if index >= slots {
                    return Err(Error::InvalidEnvironment);
                }
            }
            if count_limit == 0 {
                return Err(Error::CountLimit);
            }
            Ok(1)
        }
        Node::Sum(left, right) => {
            let (l, r) = child_counts(rows, left, right)?;
            if r > count_limit - l {
                return Err(Error::CountLimit);
            }
            Ok(l + r)
        }
        Node::Product(left, right) => {
            let (l, r) = child_counts(rows, left, right)?;
            if r == 0 {
                return Ok(0);
            }
            if l > count_limit / r {
                return Err(Error::CountLimit);
            }
            Ok(l * r)
        }
    }
}

/// Check topology, environment slots, and exact counts before publishing an
/// index. A child is an earlier row, which may be shared by several parents.
pub fn compile(
    input: &[Node],
    slots: usize,
    node_limit: usize,
    count_limit: u128,
) -> Result<Index, Error> {
    if input.len() > node_limit || input.len() > MAX_CELLS {
        return Err(Error::NodeLimit);
    }
    let mut rows = Vec::new();
    while rows.len() < input.len() {
        let node = input[rows.len()];
        let count = node_count(&rows, node, slots, count_limit)?;
        rows.push(Row { node, count });
    }
    Ok(Index { rows })
}

fn push_token(prefix: &mut Vec<Token>, token: Token, limit: usize) -> Result<(), Error> {
    if prefix.len() == limit {
        return Err(Error::TokenLimit);
    }
    prefix.push(token);
    Ok(())
}

fn read_node(rows: &[Row], index: usize) -> Node {
    rows[index].node
}

fn emit(
    rows: &[Row],
    node: usize,
    ordinal: u128,
    depth: usize,
    visits: &mut usize,
    prefix: &mut Vec<Token>,
    token_limit: usize,
) -> Result<(), Error> {
    if depth == 0 {
        return Err(Error::DepthLimit);
    }
    if *visits == 0 {
        return Err(Error::VisitLimit);
    }
    *visits -= 1;
    match read_node(rows, node) {
        Node::Empty => Err(Error::InvalidNode),
        Node::Atom(Atom::Zero) => push_token(prefix, Token::Atom(Atom::Zero), token_limit),
        Node::Atom(Atom::Argument) => push_token(prefix, Token::Atom(Atom::Argument), token_limit),
        Node::Atom(Atom::Environment(index)) => {
            push_token(prefix, Token::Atom(Atom::Environment(index)), token_limit)
        }
        Node::Sum(left, right) => {
            let first_count = rows[left].count;
            if ordinal < first_count {
                emit(rows, left, ordinal, depth - 1, visits, prefix, token_limit)
            } else {
                emit(
                    rows,
                    right,
                    ordinal - first_count,
                    depth - 1,
                    visits,
                    prefix,
                    token_limit,
                )
            }
        }
        Node::Product(left, right) => {
            let right_count = rows[right].count;
            push_token(prefix, Token::Add, token_limit)?;
            emit(
                rows,
                left,
                ordinal / right_count,
                depth - 1,
                visits,
                prefix,
                token_limit,
            )?;
            emit(
                rows,
                right,
                ordinal % right_count,
                depth - 1,
                visits,
                prefix,
                token_limit,
            )
        }
    }
}

impl Index {
    pub fn count(&self, root: usize) -> Result<u128, Error> {
        if root >= self.rows.len() {
            return Err(Error::InvalidNode);
        }
        Ok(self.rows[root].count)
    }

    /// Read one witness as prefix syntax. The visit budget counts each
    /// selected provenance row. A failed read publishes no token buffer.
    pub fn read(&self, root: usize, ordinal: u128, limits: ReadLimits) -> Result<Read, Error> {
        let count = self.count(root)?;
        if ordinal >= count {
            return Ok(Read::Done);
        }
        if limits.depth > MAX_DEPTH {
            return Err(Error::DepthLimit);
        }
        if limits.tokens > MAX_CELLS {
            return Err(Error::TokenLimit);
        }
        let mut prefix = Vec::new();
        let mut remaining = limits.visits;
        emit(
            &self.rows,
            root,
            ordinal,
            limits.depth,
            &mut remaining,
            &mut prefix,
            limits.tokens,
        )?;
        Ok(Read::Witness {
            prefix,
            next: ordinal + 1,
            visited: limits.visits - remaining,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const LIMITS: ReadLimits = ReadLimits {
        depth: 20,
        visits: 1024,
        tokens: 1024,
    };

    #[test]
    fn keeps_equal_behavior_syntax_and_product_order() {
        let input = [
            Node::Atom(Atom::Zero),
            Node::Product(0, 0),
            Node::Sum(0, 1),
            Node::Atom(Atom::Argument),
            Node::Sum(3, 0),
            Node::Product(2, 4),
        ];
        let index = compile(&input, 0, 16, 16).unwrap();
        assert_eq!(index.count(2), Ok(2));
        assert_eq!(
            index.read(2, 0, LIMITS),
            Ok(Read::Witness {
                prefix: vec![Token::Atom(Atom::Zero)],
                next: 1,
                visited: 2,
            })
        );
        assert_eq!(
            index.read(2, 1, LIMITS),
            Ok(Read::Witness {
                prefix: vec![Token::Add, Token::Atom(Atom::Zero), Token::Atom(Atom::Zero)],
                next: 2,
                visited: 4,
            })
        );
        assert_eq!(index.count(5), Ok(4));
        assert_eq!(
            index.read(5, 2, LIMITS),
            Ok(Read::Witness {
                prefix: vec![
                    Token::Add,
                    Token::Add,
                    Token::Atom(Atom::Zero),
                    Token::Atom(Atom::Zero),
                    Token::Atom(Atom::Argument)
                ],
                next: 3,
                visited: 7,
            })
        );
        assert_eq!(index.read(5, 4, LIMITS), Ok(Read::Done));
    }

    #[test]
    fn reads_one_witness_from_two_to_the_sixty_four_choices() {
        let mut input = vec![
            Node::Atom(Atom::Zero),
            Node::Atom(Atom::Argument),
            Node::Sum(0, 1),
        ];
        for child in 2..8 {
            input.push(Node::Product(child, child));
        }
        let count = 1u128 << 64;
        let index = compile(&input, 0, 16, count).unwrap();
        assert_eq!(index.count(8), Ok(count));
        match index.read(8, count - 1, LIMITS).unwrap() {
            Read::Witness {
                prefix,
                next,
                visited,
            } => {
                assert_eq!(next, count);
                assert_eq!(visited, 191);
                assert_eq!(prefix.len(), 127);
                assert_eq!(
                    prefix
                        .iter()
                        .filter(|token| **token == Token::Atom(Atom::Argument))
                        .count(),
                    64
                );
            }
            Read::Done => panic!("finite ordinal was lost"),
        }
        assert_eq!(index.read(8, count, LIMITS), Ok(Read::Done));
        assert!(matches!(
            compile(&input, 0, 16, count - 1),
            Err(Error::CountLimit)
        ));
    }

    #[test]
    fn checks_empty_rows_invalid_indices_and_read_capacity() {
        let input = [
            Node::Empty,
            Node::Atom(Atom::Environment(0)),
            Node::Product(0, 1),
            Node::Sum(0, 1),
        ];
        assert!(matches!(
            compile(&input, 0, 16, 16),
            Err(Error::InvalidEnvironment)
        ));
        assert!(matches!(
            compile(&[Node::Sum(0, 0)], 1, 16, 16),
            Err(Error::InvalidNode)
        ));
        assert!(matches!(compile(&input, 1, 3, 16), Err(Error::NodeLimit)));
        let index = compile(&input, 1, 16, 16).unwrap();
        assert_eq!(index.read(2, 0, LIMITS), Ok(Read::Done));
        assert_eq!(index.read(4, 0, LIMITS), Err(Error::InvalidNode));
        assert_eq!(
            index.read(3, 0, ReadLimits { depth: 1, ..LIMITS }),
            Err(Error::DepthLimit)
        );
        assert_eq!(
            index.read(
                3,
                0,
                ReadLimits {
                    visits: 1,
                    ..LIMITS
                }
            ),
            Err(Error::VisitLimit)
        );
        assert_eq!(
            index.read(
                3,
                0,
                ReadLimits {
                    tokens: 0,
                    ..LIMITS
                }
            ),
            Err(Error::TokenLimit)
        );
        assert_eq!(
            index.read(3, 0, LIMITS),
            Ok(Read::Witness {
                prefix: vec![Token::Atom(Atom::Environment(0))],
                next: 1,
                visited: 2,
            })
        );
    }
}
