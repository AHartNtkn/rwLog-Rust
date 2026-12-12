flake:
let
  aeneas = (builtins.getFlake flake).packages.${builtins.currentSystem}.aeneas;
in
aeneas.overrideAttrs (old: {
  patches = (old.patches or [ ]) ++ [
    ./aeneas-trait-method-binders.patch
    ./aeneas-lean-models.patch
  ];
})
