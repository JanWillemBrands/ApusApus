# Bend-generated CNP

Facade.bend is the CNP boundary for the tinyGLL-compatible grammar-as-written model.
Main.bend now receives a grammar through ReaderEffect.c; that effect currently constructs one fixed smoke grammar while the tinyGLL surface reader is being implemented.

The intended generated command is:

    bend Bend/cnp/Main.bend -o BendGenerated/CNP/bend_cnp.c

The generated C source must be treated as a build artifact. The handwritten C reader
will be embedded through a .c effect import and will construct Spec.Production
and token-list terms; it must not reimplement EBNF lowering or CNP.
