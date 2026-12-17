# Apus in Bend

A specification of Apus grammars and their parse trees, with proven algorithms: the GLL
parser, the exact set of parse-tree steps, the three phases of the Oracle (lookahead,
`@left`/`@right`; `@prefer`/`@avoid`; `@longest`/`@shortest`), and the LL(1) and prediction
laws. A grammar as written (`SYNTAX.bend`) means its translation to a small BNF core
(`EBNF.bend`, `CORE.bend`); every definition and proof works on the core (see "The design"
below). Swift Apus is tested against it (`TESTING.md` § 8d).

## How to check

```
./gates.sh --verdict        # every gate below, with the Lean-proven kernel
bend PROOF.bend             # the shared gate: ALL PROOFS CHECK when every law in LAWS.bend holds
(cd cnp && bend PROOF.bend) # the laws of one parser variant (cnp/, lazy/)
bend EXAMPLES.bend          # the examples
bend swift/split.bend       # one Swift Apus case against the exact set
```

There is one gate per parser variant, so the laws behind a parser can be read and checked on
their own. `LAWS.bend` here holds what every parser shares: the exact set and the parsers that
hand it out for the comparisons, the oracles, facts about LL(1) grammars, the checks that hold
however a set of steps was computed, and the covers. Each variant's directory has its own
`LAWS.bend` and `PROOF.bend`; its proof files stay here, imported with `../`:

| Gate | Parser variant | Engine |
|---|---|---|
| `.` | what every parser shares | the exact parser and the oracles (`EXACT.bend`, `ORACLE.bend`, `EXTENT.bend`) |
| `cnp/` | CNP, with and without prediction (tinyGLL's CNP) | `GLL.bend` |
| `lazy/` | lazy CNP with the frontier and the empty stamp (tinyGLL's lazy CNP) | `LAZY.bend` |

`LAWS.bend` states the claims and nothing else; `PROOF.bend` proves each one (`def
Laws.<name>`) and imports the proof files it needs, so the gate checks them all. Checked on its
own, `LAWS.bend` reports its claims as open.

## What to read

To see what is specified and claimed, read `LAWS.bend` (the claims), then the meaning in
`SYNTAX.bend`, `CORE.bend`, `EBNF.bend`, `GUARD.bend`, `PREFER.bend`, `ORACLE.bend`,
`EXTENT.bend` and `LL1.bend` (in each, the part headed "THE MEANING" or the definitions with
capital-letter type names). The proof files and the algorithms need not be read: the gate
checks them.

**Reading Bend.** `type T is Data:` lists the shapes of a value. `def f(x: A) -> B:` is a
function; one returning `Bool` is a check. A definition returning `Type` is a statement, and
these forms build them:

| Written | Read |
|---|---|
| `{a == b : T}` | a equals b (`{c == True{} : Bool}`: the check c holds) |
| `P & Q` | P and Q |
| `P -> Q` | if P, then Q (`P -> Empty`: P is impossible) |
| `@x: T -> P` | for every x of type T, P |
| `&x: T -> P` | there is an x of type T with P |
| `Unit` | nothing to show |
| `Some{x}`, `None{}` | an answer x; no answer |
| `[a, b]`, `x <> xs` | a list; x in front of the list xs |
| `0n`, `1n+n` | the numbers 0 and n + 1 |

A `+` before a name or type only tells Bend that the value may be used more than once.

| File | What it is |
|---|---|
| `LAWS.bend` | The claims every parser shares: the exact set, the phases, their answer laws, LL(1) grammars, the checks, the covers |
| `PROOF.bend` | The shared gate: each claim's proof, and the proof files it needs |
| `cnp/LAWS.bend`, `cnp/PROOF.bend` | The claims about CNP (`GLL.bend`) and their gate |
| `lazy/LAWS.bend`, `lazy/PROOF.bend` | The claims about lazy CNP with the frontier (`LAZY.bend`) and their gate |
| `gates.sh` | Runs every gate |
| `SYNTAX.bend` | The grammar as written: productions, items, brackets, the marks, and Swift's steps (slots in the grammar as written) |
| `CORE.bend` | L0: productions over terminals and nonterminals, trees of leaves and nodes, `reads`, steps, the exact set |
| `EBNF.bend` | L1: what an EBNF grammar means, as its translation to the core (towards Swift, and towards LL(1)), and the map from core steps to Swift's slots |
| `EBNF_EX.bend` | The translation on examples: core trees read the input, and their steps, mapped to Swift's slots, are the expected steps, written out |
| `GLL.bend` | The GLL engine on the core (not trusted); steps are written without a duplicate check (each is written once, `PROOF_ONCE.bend`), and return edges are added without one (Afroozeh), which holds on the BNF core only: an engine with native EBNF loops (tail-call rounds) or inline steps, like tinyGLL and its lazy CNP, offers the same edge twice and needs the check (LazyCNP.md). It takes a predictor: none, or a set of allowed next tokens per production (Scott's predict sets) |
| `CHECK.bend` | The closedness check on the engine's final state (for the descriptors a predictor admits), and the checked parser `checkedSteps` |
| `PROOF_GLL.bend` | Proof that the checked parser misses no step of any parse tree: `gll_every_parse_step` |
| `GLL_EX.bend` | The engine on the examples' translations, against the expected checked and exact sets, written out |
| `RUN.bend` | The engine's invariant (every seen descriptor done or still to do, clusters seeded, return edges met with every pop, everything belonging to a known cluster, to-do descriptors seen, every descriptor, return edge, pop and step within the grammar and the input), the relation an adding operation keeps, the measure (unseen descriptors within bounds, plus the to-do list), and what the steps rest on (`groundOk`) |
| `RUN_EX.bend` | The invariant evaluated at every iteration of example runs (left recursion, an optional, a cyclic nullable grammar) |
| `PROOF_RUN.bend` | Every operation and every iteration of the worklist engine keeps the invariant, so a finished run is closed: `engine_closed`, and the checked parser answers whenever the engine finishes (`checked_answers`); no iteration raises the measure, so the engine finishes with enough fuel (`gll_finishes`) and the checked parser always answers (`checked_always_answers`); a finished run's steps lie within bounds (`final_steps_bounded`) |
| `PROOF_ONCE.bend` | The engine writes every step once, with any predictor and any fuel: `gll_writes_once`. Each step has a source, the descriptor whose processing wrote it; a descriptor is processed once, and a step after a nonterminal is written once per new pop and return edge |
| `PROOF_COUNT.bend` | Counting for the measure: every descriptor within bounds lies in the universe, and seeing a new one lowers the count of unseen ones; small facts about step lists |
| `PROOF_NEEDS.bend` | Pruning's needs loop on steps within bounds: with the same fuel it finishes with closed needs (`needs_closed`), so pruning hands out its steps (`pruned_answers`) |
| `PROOF_WITNESS.bend` | The witness search finds what is there: on facts closed under the rules of the kept steps, a parse tree of kept steps that contains the target gives the root search a forest (`root_found`, by a walk over the tree); with fuel 1 + twice the size of the descriptor universe the fixpoint ends closed (`witness_closed`) |
| `PROOF_WSOUND.bend` | The witness search is sound: every fact's forest reads its segment, and a flagged one contains the target, so the root search hands out only parse trees of the input that contain the target (`witness_good`); with a witness for every kept step the exact parser answers (`exact_from_answers`) |
| `PROOF_GROUND.bend` | Every engine operation keeps every step, descriptor, return edge and pop resting on earlier steps (`groundOk`, RUN.bend): `ground_step`, `initial_ground` |
| `PROOF_FOUND.bend` | On grounded steps and needs reached from the root in order, closed witness facts give every kept step a witness: `found_root` |
| `PROOF_GROW.bend` | The grown tables close: each round adds a fact from a finite universe or changes nothing (`nulls_closed`, `firsts_closed`, `follows_fix`), so with fuel 1 + the table size `tablesClosed` holds on every grammar (`tables_closed`) |
| `PROOF_ANSWER.bend` | The twin answers, stage by stage: the pruned parser with fuel 1 + the size of the descriptor universe (`pruned_parser_answers`), the engine's final state is grounded (`final_ground`), the exact parser with fuel 1 + twice that size (`exact_parser_answers`), and the predicting parser with fuel 1 + that size + the table size (`predicted_parser_answers`) |
| `PRUNE.bend` | Pruning to the steps a parse tree of the whole input needs, with its closedness check |
| `PROOF_PRUNE.bend` | Proof that pruning keeps every step of every parse tree: `prune_every_parse_step` |
| `WITNESS.bend` | The covering witness search (not trusted): one fact per segment and flag, a least fixpoint, grown until the facts are closed (at most `fuel` rounds); a node of an empty right side is found only from its empty step, so trees use only the given steps |
| `EXACT.bend` | The exact parser `exactSteps`: pruned steps, handed out only when checked witness trees cover them |
| `PROOF_EXACT.bend` | Proof that the exact parser's set is exact: `gll_bsr_exact` |
| `PROOF_SPELL.bend` | Proof that a tree which fits, uses only exact steps and is as long as the input spells it: `exact_trees_spell` |
| `EXACT_EX.bend` | The exact parser on the examples against the expected sets, written out, and on a cyclic grammar |
| `SETS.bend` | Sets of naturals and the nullable nonterminals (grown, checked closed), shared by the rule on preference cycles and the LL(1) tables |
| `LEMMAS.bend` | Facts about Bool, Nat and lists |
| `PROOF_BASICS.bend` | Small facts about Bool, Nat and lists shared by the core's proofs |
| `GUARD.bend` | Phase 1 on the core: what lookahead, @left and @right mean, step by step (a tree is admissible when each of its steps keeps the rules it decides), the rules as written moved onto core productions, and phase 1's three-valued verdict on a step; "does q derive w" is judged by the closure of `CLOSURE.bend` |
| `PREFER.bend` | Phase 2 on the core: what @prefer and @avoid mean, step by step (a completed step is beaten when a higher-ranked production of its nonterminal has a rival over the same tokens whose steps keep their rules), the marks as written moved onto core productions, phase 2's verdict on a step, and the rule `noPreferenceCycle` (an outranking production lies on no cycle that reads no input; nullable sets from `SETS.bend`) |
| `ORACLE.bend` | The oracle: the exact set, filtered by both verdicts at once; any Unknown means no answer. A chosen tree is one whose steps all keep their rules and complete no beaten node. `oracleWith` takes its steps from a `Source`: the exact parser on G, or on a factoring of G (`Factored`), carried back |
| `CLOSURE.bend` | "Does q derive w" without sub-parses: segments of w grown Earley-style with every step allowed, each with a forest (not trusted), until they are closed, and the check that they are |
| `PROOF_CLOSURE.bend` | The closure decides derivation: a closed set without q's whole segment leaves no forest (`walk`), the growth ends closed (`closure_closed`), and a completing segment's forest reads w (`closure_found`) |
| `PROOF_DECIDE.bend` | The questions phase 1 asks are answered soundly: Yes only with a checked forest, No only when the closed segments do not complete q |
| `PROOF_GUARD.bend` | Phase 1's verdict is right: a step answered Yes keeps its rules, one answered No does not |
| `RIVAL.bend` | Phase 2's rival search: segments of the input grown Earley-style through steps phase 1 answers Yes, each with a forest (not trusted), until they are closed, and the check that they are |
| `PROOF_RIVAL.bend` | A rival completes its segment in a closed set (`walk`), so a closed set without it leaves no rival |
| `PROOF_RIVAL_GROW.bend` | The rival closure answers: when phase 1 decides every step within bounds (`decided`), with fuel 1 + the size of the descriptor universe the segments grown from m at i are closed and have m's start (`rival_closed`); segment keys are counted as descriptors |
| `PROOF_RIVAL_SOUND.bend` | The rival's certificate is sound: every grown segment's forest reads its prefix of items and has only steps phase 1 answers Yes (`grow_ok`), so a segment that completes m passes `certWith`; with `rival_closed`, phase 2's rival verdict is never Unknown when phase 1 decides (`rival_decided`) |
| `PROOF_LIVE.bend` | Dropping dead wood keeps exactly the chosen trees: a step is dropped only when no tree found so far covers it and its closed witness search finds no tree inside the oracle's set (`live_embeds`), from any source (`live_with`) |
| `PROOF_WINSIDE.bend` | The witness search stays inside its steps: every forest and every tree it or the cover loop hands out uses only the given steps (`witness_in`, `cover_in`) |
| `PROOF_ORACLE_ANSWERS.bend` | The oracle answers: with fuel 1 + twice the size of the descriptor universe, the exact set lies within bounds and no verdict on it is Unknown (`oracle_answers`) |
| `PROOF_EXTENT_ANSWERS.bend` | The chosen set and the selecting oracle answer with that fuel (`chosen_answers`, `extent_answers`) |
| `PROOF_VERDICT.bend` | The verdicts are decided: with fuel 1 + the size of the descriptor universe, phase 1 answers every step Yes or No (`phase1_decides`), and phase 2 every step within bounds (`phase2_decides`) |
| `PROOF_PREFER.bend` | Phase 2's verdict is right: a step answered Yes is not beaten, one answered No is (its certificate is a rival) |
| `PROOF_ORACLE.bend` | Proof that the oracle's set is exactly the steps of the chosen parse trees: `oracle_exact`; from any source, since the proof needs of its set only that it holds every step of every parse tree of G (`source_all`), and the verdicts depend on G, the marks and the input, not on the set: `oracle_with` |
| `ORACLE_EX.bend` | The oracle on @left, @right, @prefer and @avoid; the rule on cyclic and acyclic grammars, and the cycle `A = @prefer A \| a`, where nothing is chosen; phase 2 with rivals that are admissible only through a later production, or never |
| `PROOF_RULE.bend` | On a grammar without a preference cycle no rival comes back to its own choice: `no_self_rival` |
| `EXTENT.bend` | Phase 3 on the core: what @longest and @shortest mean, step by step (a step is out when it stands on a reading of its production that another reading to the same end beats on the marked items; readings may be stitched from steps of chosen trees), the marks as written moved onto core items, the chosen set (the oracle's set without dead wood: one pass keeps the trees it finds, searches only for steps none of them covers, and drops a step only when its search is closed, `liveFrom`) handed out only with witness trees inside it, and the selecting oracle (exact, no Unknown); `chosenWith` and `selectedWith` take a `Source` |
| `PROOF_EXTENT.bend` | Proof that the chosen set is exact (every step lies on a chosen tree) and that the selecting oracle's set is exactly the steps of the selected trees: `extent_exact`, and from any source `extent_with` |
| `EXTENT_EX.bend` | The selecting oracle on @longest and @shortest, on an item and on a nonterminal |
| `LL1.bend` | LL(1) on the core: nullable, FIRST and FOLLOW read from trees, what a production predicts, LL(1) at a nonterminal and everywhere; LL(1) of a grammar as written is LL(1) of its translation towards LL(1) |
| `PROOF_LL1.bend` | An LL(1) grammar is unambiguous (`ll1_unambiguous`), and LL(1) at one nonterminal decides it (`ll1_at`) |
| `TABLES.bend` | The LL(1) tables (nullable, FIRST, FOLLOW) grown untrusted and checked closed, the predict sets, the check `ll1ByTables`, and the check at one nonterminal `ll1AtByTables` |
| `TABLES2.bend` | The LL(2) tables, as ApusApus predicts (Grammar.populateLL2): one-token strings, pairs and FOLLOW2 grown untrusted and checked closed (`tables2Closed`); the lookahead pair `TokPair` (`laAt`); what a production admits for any caller (`predict2Of`: a pair of its right side, its one token and FOLLOW, or FOLLOW2 when it reads nothing) and for one that must read something (`start2Of`) |
| `TABLES_EX.bend` | The LL(1) check on examples, including clashes only FOLLOW shows |
| `PROOF_TABLES.bend` | LL(1) by the tables is LL(1): `tables_ll1_sound` |
| `PROOF_LL1_AT_TABLES.bend` | Partially LL(1) grammars: the check at x gives LL(1) at x (`tables_ll1_at`), and prediction then admits at most one production of x per next token (`seeds_one_at`) |
| `PREDICT.bend` | The predicting parser `predictedSteps`: predict sets from the checked tables, the engine run with them, the final state checked closed for what prediction admits; the LL(1) parser `ll1Steps`: tables that pass the LL(1) check, and a final state also supported |
| `PROOF_PREDICT.bend` | Prediction admits every node of every parse tree, so the predicting parser misses nothing: `predict_every_parse_step` |
| `PREDICT_EX.bend` | The predicting parser on examples, including a production predicted only by FOLLOW; the LL(1) parser's set is exactly the tree's steps where the plain parser has dead wood, and a grammar that is not LL(1) gets no answer |
| `VIEW.bend` | A GLL state is a view of its steps: descriptors, clusters, return edges and pops read off a set of steps (clusters grown, not trusted), and the step check `checkedSteps` / `checkWith`: the view passes the closedness check |
| `PROOF_VIEW.bend` | A set of steps that passes the step check, however computed, misses no step of any parse tree: `steps_every_parse_step` (PROOF_GLL's walk on the view) |
| `LAZY.bend` | The lazy parser (LazyCNP.md): GLL with prediction, each descriptor run in place while the grammar is deterministic (tokens without descriptors, single-production calls without cluster or return edge), the open calls turned into clusters at a split; tinyGLL's frontier (a path goes fast only beyond where earlier paths did) and the empty stamp (a call that read nothing returns as stamped when called there again); `lazySteps` hands out the finished run's steps, with no step check and no fallback |
| `REUSE.bend` | Lazy CNP with the gate and reuse, as ApusApus runs it: every call run in place leaves a stamp (where it returned, or that it died), and a later call there on any path goes on as the stamp says, without tinyGLL's frontier; a path returning in place into a registered caller claims its descriptor (not trusted; laws to come in `apus/`) |
| `REUSE_EX.bend` | The reusing parser on examples: the predicting engine's steps, each once, passing the step check, supported; its work against CNP and lazy CNP with the frontier |
| `PROOF_LAZY.bend` | The lazy parser misses nothing when it answers (`lazy_every_parse_step`, from `lazy_complete` with closed tables), always answers with enough fuel (`lazy_parser_answers`, from `lazy_finishes` and `tables_closed`), and saves work when its state is supported (`lazy_saves_work`, PROOF_SUPPORT's proof with the lazy parser's run) |
| `LAZY_LOG.bend` | The lazy engine with a ghost log (every item visited with the calls open above it, every stamp) and the eight checks P1–P8 on the log (LazyCNP.md, section 5) |
| `PROOF_LAZY_WALK.bend` | A finished run whose log passes the eight checks, with the start a cluster, holds every step of every admitted parse tree: `lazy_walk_complete` |
| `PROOF_LAZY_RUN.bend` | The logged run (LAZY_LOG.bend) is the lazy run step for step (`run_sim`); how the log's rules survive new events and a grown state |
| `PROOF_LAZY_STATE.bend` | What each engine operation keeps: PROOF_RUN's state invariant without its closure parts, for a step, a pop, a call by GLL and registering the open path (`step_ok`, `leave_ok`, `call_ok`, `openup_ok`) |
| `PROOF_LAZY_INV.bend` | The inline run keeps the log's invariant (ghost ids, the calls open on the stack); whenever the logged run finishes its log passes the eight checks (`run_ok`, `lazy_checks`), so lazy CNP is complete: `lazy_complete` |
| `BUDGET.bend` | The lazy parser's budget: `depthBound`, the fuel one run in place needs at most (3 + 3R + (3R + 3) per (production, position) pair, R the longest right side), and `isDone` |
| `PROOF_BUDGET.bend` | The lazy parser always finishes within a polynomial budget (`lazy_finishes`): one run in place is never cut when its fuel is at least a potential that every transition lowers (`item_ends`: items left, plus 3R + 3 per pair not yet covered by an open call, a stamp or the position), so every descriptor's run ends within `depthBound` (`run_inline_ends`); every run keeps descriptors, edges and pops within bounds and never raises the measure (`inline_good`), so the loop ends within 1 + \|univ\| rounds (`run_done`) |
| `LAZY_EX.bend` | The step check accepts the plain engine's steps and refuses them with one missing; on eight grammars the lazy parser hands out the predicting engine's steps without falling back; on an LL(1) list of 8 tokens 1 descriptor and 1 cluster against 27 and 10; the lazy parser's state is supported and within the plain engine's; the empty chain `S = A1 A1 . … = ε` needs no fallback (`chain_no_fallback`, which the engine without the stamp fails) |
| `NEED.bend` | Seeding by need (LazyCNP.md, section 5): a call starts the productions its caller's need admits (`NPred`, `byNeedOf`: predict sets, and FIRST sets for a caller that must read something); the check that asks every return edge's seeds by its need (`closedByNeed`), the view of a set of steps by need and its check (`checkBy`, `checkByTables`, and with two tokens `byNeed2Of`, `checkByTables2`); and GLL seeding by need (`parseBy`), checked, not trusted |
| `PROOF_NEED.bend` | A state closed by need has every step of every parse tree its predictor admits by need (the walk of PROOF_GLL with seeds from the return edges), the predictor from the tables admits every parse tree by need (FIRST for a caller that must read something, `first_in`), so a set of steps passing the check by need misses nothing: `need_every_parse_step` |
| `PROOF_NEED2.bend` | The same with two tokens of lookahead: a forest that reads one token or two has them among its items' one-token strings or pairs (`ones_in`, `pairs_in`), so the two tokens at the start of a forest, given what follows it, are admitted as a production would admit them (`cont2_in`); the walk carries FOLLOW and FOLLOW2 down the tree: `need2_every_parse_step` |
| `NEED_EX.bend` | `< ( d \| ε ) >` towards LL(1): GLL seeding by need makes 18 descriptors where the predicting engine makes 27; its steps pass the check by need and hold the exact steps; the check that ignores needs refuses them |
| `STEPCHECK.bend` | Swift Apus's own steps checked, not recomputed (LazyCNP.md, section 5): Swift's steps mapped to the core (`fromSwift`), the steps Swift does not record (shapes, E, a round's non-link dots) completed untrusted, then the check by need with two tokens of lookahead, as Swift predicts (`checkByTables2`, `need2_every_parse_step`); `stepsReport` says Closed, or Open with the steps the GLL rules ask for and Swift lacks, in Swift's slots. Used by `BendCheck.stepsPassTheCheck` |
| `STEPCHECK_EX.bend` | Swift's steps of a loop pass the check; with one dropped, the report names it |
| `COVER.bend` | Covers (Gray and Harrison, JACM 1972; Nijholt, LNCS 93, 1980; LazyCNP.md, section 2), stated on parse steps: a grammar F covers G when every parse tree of G has one of F whose steps, carried back by a map, include its steps. The map (`StepMap`: rules Same, AtStart, Through, Joined, Rooted, RootedHead) and `lift`; the primitives as grammar functions with their maps: `inline` (a leading nonterminal), `abstract` (left factoring, a new nonterminal), `group` (X = B, B = the alternates) and `loop` (X = B \| X R as X = B L, L = R L \| ε; a round's steps find the start of its X through the roots, `rootsAfter`); `leftLoop` is group, abstract on the leading X, and loop. A removed production keeps its place with a dead left side. A factoring as data (`Prim`, `grammarOf`, `chainOf`) and its checks (`okPrims`) |
| `PROOF_COVER.bend` | The map is monotone (the roots too); covers compose and carry every parse step back, also from the step check and the lazy parser: `covers_chain`, `cover_every_parse_step`, `lazy_cover_every_parse_step` |
| `PROOF_INLINE.bend` | Inline is a cover (`inline_covers`): each node of p, X = Y γ, with its first child a node of Y's production q, maps to one node of the new production \|G\| + q; the mapped tree reads the same input in F, and its steps carried back by the inline's rules include the G tree's steps; `inline_is`: `inline` returns that grammar and map |
| `PROOF_ABSTRACT.bend` | Abstract is a cover (`abstract_covers`): a node of one of the abstracted productions maps to a node of X = α N whose last child, a node of N, holds the children after α; its steps over α stand for the same steps (Same), N's for the steps after α, started where X's node starts (Joined, found through the step of α's last item); `abstract_is`: `abstract` returns that grammar and map. Neither N nor dead need be fresh |
| `PROOF_GROUP.bend` | Group is a cover (`group_covers`): it is abstract with nothing shared, so trees map as there (`mapA`, a = 0) and B's steps stand for the same steps (Same) |
| `PROOF_LOOP.bend` | Loop is a cover (`loop_covers`): a tree maps by its spine, the rounds still to come passed down (`mapL`), so every round's L node is a subtree of the one F tree; the image reads the same input (`reads_L`), and every step comes back (`steps_L`): those of X = X R from their round's L step through a root, found with fuel up to where the round starts since every round reads a token |
| `PROOF_FACTOR.bend` | A factoring whose primitives are admitted is a cover: each primitive from its check, composed by `covers_chain` (`factor_covers`) |
| `COVER_EX.bend` | Each primitive, a chain inline-inline-abstract (M2), two identical readings merged (M4), and left recursion as a loop (ambiguous, empty base, two rounds, indirect through inline): the exact steps of G are among the exact steps of F carried back. The oracles through a loop: @left, @right, >!>, @prefer, @avoid, @longest, @shortest, alone and together, choose and select the same as on G; and through M2 and through left recursion as a `Source` |
| `SUPPORT.bend` | Support: the facts of an engine state, the engine's rules on facts (with its predictor), the facts reached from the root, and `supported` (every fact of the state is reached) |
| `SUPPORT_EX.bend` | Support on examples: plain and predicting runs are supported, and the predicting run's facts lie inside the plain run |
| `PROOF_HOLD.bend` | Goals for the facts reached: in a closed plain state, or on a parse tree (a Bool search over the tree's steps); lists of facts |
| `PROOF_STATE.bend` | Every rule keeps the goal "in a closed plain state" |
| `PROOF_TREE.bend` | Every rule of the predicting engine keeps the goal "on a parse tree of an LL(1) grammar": the node of a step, cursors, seeds by table conflicts, resumes by `compare` |
| `PROOF_SUPPORT.bend` | Every fact of a supported state holds the goal (one induction): `predict_saves_work`, and `ll1_no_dead_wood` (the LL(1) parser's set is exact) |
| `PROOF_SUPPORTED.bend` | The engine's run is supported: each iteration adds facts at most two rounds of the support rules deeper than the descriptor it takes, and the measure drops at every iteration, so with fuel 1 + twice the size of the descriptor universe a finished run lies within the reached facts (`final_supported`), `Sup.supportedState` answers (`supported_answers`) and the LL(1) parser answers on an LL(1) grammar (`ll1_parser_answers`) |
| `EXAMPLES.bend` | Every example file above, checked at once |
| `COMPARE.bend` | Swift Apus against the core: a grammar as written, its marks, an input and Swift's steps (exported by `ApusApusTests/BendExport.swift`), next to the core's exact, chosen or selected set mapped to Swift's slots; the dead wood of the oracles' sets is dropped first. It tries small fuels first and doubles them, up to the fuel with which each set is proven to come, so it always answers |

Run each with `bend <file>`; each prints ALL PROOFS CHECK. The growth loops (`WITNESS.bend`,
`CLOSURE.bend`, `RIVAL.bend`) stop as soon as their facts are closed: their fuel is only a
bound, so the proven fuel (about twice the descriptor universe) costs no more than needed.

## The design

### Principles

- **Bend is the reference.** The meaning of every annotation is defined here. Swift's engine
  implements it; the tests compare Swift with Bend, never the other way.
- **Pure reasons only.** A rule needs a language-design reason that holds for any grammar. That
  a particular grammar (such as `Swift.apus`) uses a form or not is no reason; such a grammar
  serves only as a regression check.
- **No desugaring in Swift.** Swift's engine keeps EBNF (it is faster, and its trees are what
  users see). The export to Bend is one to one; the translation to the core happens inside the
  spec, so its meaning is specified too.
- **Rules, not implementation limits.** Where an oracle does not handle a well-formed form, the
  oracle is incomplete; that is no reason to forbid the form.
- **Keyed facts, never lists of trees.** A cyclic grammar has infinitely many trees
  (`A = A | "a"` reads `a` as `A(a)`, `A(A(a))`, …). GLL records each descriptor, call and step
  once, keyed by slot and positions, and every algorithm here that reasons about trees does the
  same: one fact per key, found as a least fixpoint. The meaning keeps every finite tree; the
  algorithms never list them.
- **Trees, not language equivalence.** The Oracle chooses among trees and the tests compare tree
  steps, so the translation must give each reading of the grammar as written exactly one tree,
  not merely keep the language (`EBNF_EX.bend`, and Swift's steps in the tests).

### The layers

| Layer | What it adds | Trees | Proved on it |
|---|---|---|---|
| L0, BNF core (`CORE.bend`) | productions `A = x1 … xn` over terminals and nonterminals; n = 0 is ε | leaf, node | the parsers, pruning, the oracles, LL(1), every law |
| L1, EBNF (`SYNTAX.bend`, `EBNF.bend`) | `( )`, `[ ]`, `{ }`, `< >`, ε as an item | none of its own: the core trees of its translation | nothing: the translation is its meaning |
| L2, annotations | guards, ranks, extent marks | — | their meaning is defined on L0 |
| L3, well-formed | no preference cycle | — | a hypothesis of `no_self_rival` only |

The parser, pruning, exactness and LL(1) laws hold for every grammar; making them conditional
on well-formedness would only weaken them.

Chomsky normal form is not the core: ε-removal and unit-rule removal merge distinct trees (a
cyclic grammar has infinitely many trees and its normal form finitely many), and they destroy
the alternatives and sequences the annotations are attached to. Its useful half, binary steps,
the core has: a step `(X = α · β, i, k, j)` is the intermediate node for the prefix α.

### The core

    Need       = Anything | Something | Nothing
    Sym        = Terminal{kind} | Nonterminal{id, need}
    Production = Production{lhs, rhs: List<Sym>}
    Tree       = Leaf{kind} | Node{production, children}
    Bsr        = Bsr{production, dot, i, k, j}

Every proof that walks a tree has two cases. A parse tree is defined with `reads` (the forest
fits the items and matches the input from a position). An occurrence's `need` carries the rules
for empty rounds (below); written nonterminals have `Anything`.

### EBNF as a translation

Each bracket occurrence gets a fresh *group* nonterminal G whose productions are its
alternatives, as written. `[ ]`, `{ }` and `< >` add a fresh *shape* nonterminal H with fixed
productions around G:

    ( τ1 | … | τn )   →  G = τ1 | … | τn
    [ … ]             →  H = ε | G¹
    { … }             →  H = ε | H G¹                   (towards Swift)
                         H = ε | G¹ H                   (towards LL(1))
    < … >             →  H = G⁰ | K,  K = G¹ | K G¹     (towards Swift)
                         H = G⁰ | G¹ K,  K = ε | G¹ K   (towards LL(1))
    ε (an item)       →  E = ε, one E for the grammar

`G¹` is an occurrence that must read something, `G⁰` one that must read nothing. A loop's body
is a group, as Swift Apus builds it: `{ τ }` and `{ ( τ ) }` mean the same.

**The translation is the meaning.** An EBNF grammar has no trees of its own: its parse trees
are the core trees of its translation, so the rewriting laws of EBNF hold by construction.
New nonterminals are named by where their bracket stands (production, path, role) and numbered
in a second, flat pass; written nonterminals and productions keep their numbers. The walk
through nested brackets uses nesting fuel, as Bend has no mutual recursion; a grammar nested
deeper has no translation and is reported (`ok`), never translated silently wrong.

Guards and ranks sit on G's productions, the alternatives as written. A shape nonterminal's
productions are generated: never ranked, marked or guarded. So the ε production of `[ ]` and
`{ }` is no rival of a pick: a skip makes no choice.

**Nullable bodies.** When a bracket's body can read nothing, `[ τ ]` over nothing is only the
skip (a pick must read something), and the rounds of a loop all read something, except the one
round of `< τ >` over nothing. These are the needs of the generated occurrences (`G¹`, `G⁰`),
checked by `reads` like any other part of a tree.

**Two translations of loops.** No L0 definition or proof depends on the direction of a loop;
only the translation does, and each family of laws uses the direction it needs:

| Laws | Need | Loops |
|---|---|---|
| parser, exact set, the three phases | steps that are Swift's yields | left-recursive |
| LL(1) (tables, unambiguous, no dead wood, `ll1_at`), prediction | the choice "another round or stop" made after each round | right-recursive |

Towards Swift, each round runs from the loop's start, as Swift records it: `H = H · G` over
`(i, k, j)` is the round's link step from the loop's start i over a round from k to j. Towards
LL(1), each round's start is where "another round or stop" is chosen; a left-recursive
production is never LL(1). A grammar as written is LL(1) when its right-recursive translation
is (Wirth's conditions, here a definition).

**The step map** (`EBNF.stepsToSwift`). Swift's yields use slots in the grammar as written
(production, path); the core's steps use (production, dot) of the translation towards Swift.
Each core production records where it came from: a sequence as written keeps its slots, a
loop's shape production gives the round's link step, and the other shapes and E give no step
of Swift's. So the map is a function from core steps to Swift's slots that drops the core's
extra steps. It is the one place where the two layers meet in the tests.

### Cyclic grammars

A cyclic grammar (`A ⇒ … ⇒ A` over the same tokens) is legal and simply ambiguous: every finite
tree counts. The set of steps that occur in some tree is finite however many trees there are,
so the laws need no exception, and every algorithm that reasons about trees (the witness search,
the oracles' closures and certificates) works on keyed facts with a least fixpoint.

### Annotations on the core

| As written | On the core |
|---|---|
| guard on a production (`ProdGuard`) or a bracket alternative (`AltGuard`) | on a production (of G, for a bracket) |
| rank on a production (`ProdMark`) or a bracket alternative (`AltMark`) | on a production (of G, for a bracket) |
| extent on a nonterminal (`NtExtent`) or a bracket (`BrackExtent`) | on an occurrence: a production and a dot |

An extent mark compares readings of the sequence it stands in, so on the core it names one item
of one production. A mark on a nonterminal is shorthand for every occurrence of it in the
grammar as written; a mark on a bracket marks the one occurrence of its G or H. Generated
occurrences are never marked: in `H = H G` the shape nonterminal occurs in its own production,
and marking it there would add a rule inside the loop. Several marks in one sequence are served
left to right (`EXTENT.bend`, `beatsAt`).

### Well-formed grammars: no preference cycle

An alternative that outranks a sibling (`@prefer` over a plain or `@avoid` sibling, a plain one
over an `@avoid` sibling) lies on no cycle that reads no input: it cannot derive, over its own
tokens, the choice it belongs to. A preferred rival that comes back to the choice it competes
in only says "the same again"; counting it could beat every reading, so that no tree is left.
The rule is a property of the grammar, checked once (`PREFER.bend`, `noPreferenceCycle`, by two
checked closed sets); cyclic grammars as such stay legal. On a well-formed grammar no rival holds
a node of its own nonterminal over all its tokens (`no_self_rival`). Swift Apus refuses such a
grammar at load time (`GrammarDiagnostics.diagnosePreferenceCycles`, exact for brackets too).

### What can go unanswered

Every algorithm answers with the fuel of the answer laws. The untrusted parts (the engine, the
pruning loop, the witness search, the closures) are checked before anything is handed out; a
failed check would be a bug, and the answer laws show none happens. The LL(1) parser
(`PREDICT.bend`, `ll1Steps`) is for LL(1) grammars only: on another grammar it answers nothing,
by design. Outside the spec, and so not exported to Bend: lexical ambiguity, layout gates, an
extent on a terminal, and an extent mark on one occurrence of a nonterminal.

## Design choices: where Swift Apus and the spec meet

Bare `@left`/`@right` means plain "derives", as `GUARD.bend` says. This makes Swift.apus forbid
the chain `f(1) {}⏎{}` that swift-syntax accepts (TODO.md, "Grammar rework for the Oracle").

`@longest`/`@shortest` are local for brackets and nonterminals alike, as `EXTENT.bend` says,
and several marks in one sequence are served left to right. Swift
Apus and the spec mean the same thing everywhere; `documentation/Oracle.md` § 5 lists the
remaining choices, which the spec makes too. A mark on one occurrence of a nonterminal is
not compared: Swift Apus reads only the mark on the nonterminal's own rule.

## What the laws promise

A law about an algorithm says what an answer means: "whenever `exactSteps` hands out a set,
it holds exactly the steps of the parse trees", and likewise for the checked and predicting
parsers and the oracles. On its own, such a law also holds for an algorithm that never
answers. The answer laws close that gap: with fuel 1 + twice the size of the descriptor
universe, the checked, pruned, exact and predicting parsers and the oracles always hand out
their sets (`checked_always_answers`, `exact_parser_answers`, `predicted_parser_answers`,
`oracle_answers`, `chosen_answers`, `extent_answers`), the engine's run is always supported
(`supported_answers`), and the LL(1) parser answers on an LL(1) grammar (`ll1_parser_answers`).
Fuel is only a bound: every loop stops when it is done.

**No fallbacks, and answers proven from the algorithm.** No algorithm hands out another
algorithm's answer when its own fails, and every answer law is proven from the algorithm's own
run (the engine's invariant, `engine_closed`), never from a check passing. A meaning law alone
is not evidence that an algorithm is right: it holds just as well for an algorithm whose check
always fails. So an algorithm whose answer law is open says so: its laws are marked
CONDITIONAL in `LAWS.bend`, with the runtime check they rest on. Open now (2026-12-15):

| Law | Rests on | Missing answer law |
|---|---|---|
| `lazy_saves_work` | `Lz.supportedState` | the lazy run is always supported |

`predict_saves_work` and `ll1_no_dead_wood` were CONDITIONAL until 2026-12-15; their answer laws
are `supported_answers` and `ll1_parser_answers` (`PROOF_SUPPORTED.bend`).

The lazy parser fell back on the predicting parser until 2026-12-04, so `lazy_answers` was
proven without lazy CNP being right; the fallback and that law were removed. Since 2026-12-05
the lazy parser has no step check either: `lazy_complete` is proven from its run, and
`lazy_parser_answers` from `lazy_finishes`.

For the comparisons with Swift Apus (`COMPARE.bend`) this means a case always gets an answer;
only the time limit of a test run can leave one uncompared, and `BendCheck` and
`BendDifferential` fail such a case, so it cannot pass unnoticed.

