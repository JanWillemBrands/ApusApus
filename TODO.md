# Active TODO

1. Accept `@abi` subscript declarations:
   ```swift
   struct S<Element> {
       @abi(subscript(i: Int) -> Element)
       subscript(i: Int) -> Element { fatalError() }
   }
   ```
   This compiles, but ApusApus rejects it.

2. Reject unknown macro introduced-name kinds:
   ```swift
   @attached(member, names: discard(class))
   macro m()
   ```
   `swiftc` and SwiftSyntax reject it, but ApusApus accepts it. Macro role errors such as
   `@freestanding(member)` are compiler/SwiftSyntax disagreements and are out of scope.

3. Fix directive boundaries:
   - Accept a trailing comment after an empty `#sourceLocation`:
     ```swift
     #sourceLocation(file: "x", line: 1)
     #sourceLocation() // comment
     ```
   - Reject residue on a `#if` directive:
     ```swift
     #if A @objc
     #endif
     func f() {}
     ```

4. Reject duplicate accessors:
   ```swift
   protocol P { var x: Int { get get throws } }
   ```
   Fix the duplicate/effect invariants before considering cases where `swiftc` and SwiftSyntax
   disagree, such as some `_modify`-without-get forms.

5. Remove the key-path residual ambiguity:
   ```swift
   #if NEVER
   \T
   .
   Protocol
   #endif
   ```
   ApusApus retains `keyPathComponents` and `keyPathExpressionStop` readings.

6. Remove the `yield` residual ambiguity:
   ```swift
   var f: () -> Void { _read { yield { } } }
   ```
   ApusApus retains expression-statement and `yieldStatement` readings.

7. Remove the `_effects` token residual ambiguity:
   ```swift
   @_effects(notEscaping _)
   func f() {}
   ```
   ApusApus retains `identifier` and `nonWordToken` readings for `_`.

8. After fixing acceptance and residual ambiguities, audit the 39 AST tree differences. Start with:
   ```swift
   import A
   .B.C
   ```
   Require a normalized structural difference before investigating a `no-normalized-difference`
   result.

9. Fix Bend EBNF origin paths for implicit closures. For a grammar such as:
   ```text
   S = { a } .
   ```
   `EBNF.stepsToSwift` currently exposes a BSR path for the implicit lowering group
   (`0/0,0,0,0,1`) in addition to the grammar-as-written closure-body path
   (`0/0,0,1`). The implicit path must be hidden; an explicitly written nested group, such as
   `{ ( a ) }`, must continue to retain its written path. Add a Bend regression example and
   update the CNP exact-BSR comparison once corrected.

10. Profile and optimize exact BSR certification without weakening the comparison contract. The
    current path is:
    ```text
    GLL.parse -> CHECK.checkedSteps -> PRUNE.prunedSteps -> WITNESS.witnesses
    -> allTreesOk -> allCovered
    ```
    The likely dominant cost is `WITNESS.witnesses`: it may run a full fact fixpoint for each
    retained BSR, repeatedly scan fact lists with linear membership checks, construct/copy parse
    forests, and then validate each witness with `Core.reads`.

11. Remove repeated tree-step reconstruction from exactness checking. `WITNESS.allCovered`
    currently tests every retained BSR against witness trees and recomputes `Core.steps` for
    those trees. Cache or carry covered-step sets while preserving the complete BSR set and its
    exactness guarantees.

12. Profile and improve the quadratic list-membership work in `PRUNE` and `GLL`. In particular,
    `PRUNE.segIn`/`segNeeds` repeatedly scan segment and BSR lists, while descriptor, cluster,
    return, and pop membership in `GLL` also use linear list searches.

13. Avoid unnecessary repeated exact-parser runs during fuel discovery. `COMPARE.stepsOf`
    doubles fuel from 8 and may rerun the checked, pruned, and witness-certified pipeline several
    times; `COMPARE.fuel` also computes `Run.univ` twice. Reuse bounded results or compute the
    fuel bound once without changing the exact result.

14. Benchmark the phase costs separately before optimizing. Output serialization is not currently
    the primary suspect because `Main.bend` prints only after `Facade.writtenSteps` completes;
    measure it separately from GLL parsing, pruning, witness certification, and fuel retries.

100. add a .gitignore file
