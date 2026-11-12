# Completeness of a verified compiler: why some passes can refuse correct programs

Reader: a compiler researcher who knows verified compilation and the basics of computability. Knows: what semantic preservation means and how CompCert is organized into passes. After reading, can: say which of CompCert's passes can be proved never to reject a program, which cannot, and why.

This note separates two properties of a compiler, correctness and completeness, shows that completeness is a legitimate formal property that undecidability does not rule out, locates the one place where undecidability does bite (a decidable checker for semantic correctness), and classifies the failure points of CompCert 3.17 by the reason their completeness cannot be proved as the code stands. The reading of CompCert refers to the source at the commit tagged for release 3.17.

## Terms

- Source language: a sequential, Turing-complete language; `Prog` is the set of its syntactically well-formed programs.
- Compiler: a total computable function `C` from `Prog` to programs of a target language together with one extra value `reject`. Totality means `C` terminates on every input.
- Acceptance set: `A = { P | C(P) is not reject }`. Because `C` is total and computable, `A` is a decidable set.
- Correctness (semantic preservation): for every `P` in `A`, the output `C(P)` refines `P`, in the sense fixed by the compiler's theorem.
- Completeness: for a stated input language `L` contained in `Prog`, every program of `L` is in `A`. A compiler that is incomplete for `L` over-rejects: it refuses a program of `L`.
- Translation validation: a pass computes a candidate output with an algorithm that is outside the proof, then runs a verified checker `V(P, Q)` on the pair; the proof covers the checker, and the pass fails when the checker answers no.
- Total pass: a pass that always returns an output. Partial pass: a pass that can return an error.

## 1. Correctness and completeness are independent properties

Correctness says what happens to the programs the compiler accepts. Completeness says which programs it accepts. A compiler that rejects every program is correct and useless; a compiler that accepts every program and returns it unchanged is correct and complete. The two properties constrain `C` in different directions, and a theorem about one says nothing about the other.

## 2. Completeness is formalizable, and undecidability does not block it

A natural worry is that "every program that runs correctly is accepted" cannot be proved because "runs correctly" is undecidable. The worry conflates two statements.

Let `G` be a class of programs defined by a semantic property, for example the programs that terminate, or the programs with no undefined behavior. By Rice's theorem `G` is undecidable whenever it is nontrivial. Since `A` is decidable, `A = G` is impossible: no compiler accepts exactly the semantically good programs. This is the true half of the worry.

Completeness only asks for one inclusion, `G` contained in `A`. The inclusion is satisfied by `A = Prog`. Correctness does not require rejecting the programs outside `G`: a nonterminating program may be accepted and compiled to a nonterminating target program, and semantic preservation holds. The identity compiler is therefore a witness that "accept every program and preserve the semantics of each" is a consistent specification. The statement "every program of `L` is accepted" is a universally quantified statement over a decidable predicate and is provable like any other program property. Undecidability of `G` plays no role.

## 3. A decidable checker cannot be complete for semantic correctness

Let an optimizing algorithm `Opt` produce a candidate `Q = Opt(P)`, and let a checker `V(P, Q)` return a Boolean. The checker is sound when `V(P, Q) = true` implies that `Q` refines `P`. The checker is complete for a family of pairs when it returns `true` on every pair of the family in which `Q` refines `P`.

"`Q` refines `P`" is a nontrivial semantic property of the pair, so by Rice's theorem no total function decides it. A checker must terminate, so a checker over arbitrary pairs is unsound or incomplete. Soundness is the premise of the correctness theorem and cannot be given up. Hence every sound checker over arbitrary pairs refuses some correct pair.

The precise statement is narrower and more useful. The checker only meets the pairs `(P, Opt(P))`. Let `S = { P | Opt(P) refines P }`. A checker that is sound and complete for this family decides `S`, because `V(P, Opt(P)) = true` holds exactly when `P` is in `S`. So a sound and complete checker for `Opt` exists exactly when `S` is decidable. When `Opt` is correct on every input, `S = Prog` and the constant checker `true` is complete; but establishing `S = Prog` is a proof of `Opt` itself, which is direct verification and needs no checker. When `Opt` relies on an analysis whose exact answer is undecidable, such as aliasing or dependence between memory accesses, `S` is in general undecidable, and incompleteness of the checker is forced.

## 4. Falling back turns over-rejection of outputs into loss of optimization

An incomplete checker refuses an output `Q`. It does not have to refuse the program `P`, because the compiler chooses `Q`. When `V(P, Opt(P))` is false, the compiler can return an output that is correct for every input by construction, for example `P` itself or an unoptimized translation of it. With this fallback the acceptance set is all of `Prog`, correctness holds for every program, and the compiler is complete. What is lost is the performance claim: the theorem no longer says that an accepted program received the optimized output. In the translation-validation setting, the two provable statements are "every program is accepted and compiled correctly" and "an output the checker accepts is correct". The statement "every program receives the optimized output and the checker accepts it" is the completeness of the checker for `Opt`, and section 3 shows when it is false.

## 5. Three reasons a pass cannot be proved complete

Reading a pass as a function defined inside the proof assistant, the completeness statement "`C(P)` is not an error for every `P` in `L`" fails to be provable in exactly one of three situations.

Reason 1: the object has no definition in the logic. In translation validation the optimizing algorithm is an external function, declared as a parameter with a type and no body. Nothing about its results can be proved, so the statement "the checker accepts the algorithm's output on every input" cannot even be unfolded. Completeness would require moving the algorithm into the logic and proving it, which gives up translation validation.

Reason 2: the acceptance set is cut by quantities internal to the compiler. The target machine is finite: frame offsets, jump distances and immediates must be encodable. The quantities that decide encodability, such as the size of a stack frame, are known only after earlier passes have made their choices. A compiler-independent definition of "legal program" that coincides with the acceptance set then does not exist. Three definitions are available: legal means accepted by the compiler, which is exact but circular as a specification; legal means satisfying an independent source-level condition that over-approximates the real limit, under which completeness is false; legal means satisfying a conservative source-level bound under which every allocation fits, under which completeness is true and provable, while programs between the bound and the real limit receive no promise. Completeness is provable only relative to the third kind of definition.

Reason 3: the statement is true but a lemma is missing. A pass that checks a well-formedness or typing condition on its input never fails on the output of a verified predecessor if the predecessor is proved to preserve that condition. Where the preservation lemma exists, the check is dead code with respect to completeness. Where it is absent, completeness is unproved rather than unprovable. Bounded fixpoint iteration belongs here as well: a dataflow analysis that gives up after a fixed number of iterations fails on inputs for which the bound is too small; proving completeness means proving the bound sufficient for every input of `L`, which may be true and hard, or false.

## 6. CompCert's partial passes classified

CompCert composes its passes in the driver module; a pass applied with the total combinator always succeeds, and a pass applied with the partial combinator can return an error that stops compilation. The table below lists every partial pass of the release 3.17 pipeline together with the failure messages its source contains. Each row is one pass. The first column names the pass as the driver names it. The second column lists the texts of the error messages found in that pass's Coq source, abbreviated where a family of messages shares a prefix. The third column gives the reason of section 5 that applies, or marks the failure as part of the definition of the input language. The fourth column says what in the source supports the classification.

| Pass | Failure messages in the source | Reason | Basis |
|---|---|---|---|
| Register allocation | "allocation analysis diverges"; "invalid register allocation at entry point"; per-instruction "At PC" messages | 1 and 3 | The allocator is an external function declared as a parameter; the checker validates its output. The diverging case is the bounded iteration of the validator's analysis. |
| CFG linearization | "Linearize: wrong enumeration"; "Linearize: duplicates in enumeration" | 1 | The block order comes from an external enumeration function declared as a parameter; the pass checks it. |
| Instruction selection | "Selection: bad switch (int)"; "Selection: bad switch (long)" | 1 | The decision tree for a switch statement is produced outside the proof and validated. |
| Inlining | "Inlining: stack too big" | 2 | The combined frame after inlining must fit the representable size; the inlining decisions come from an external heuristic, and the frame size is an internal quantity. |
| Common subexpression elimination | "CSE failure" | 3 | The dataflow solver stops after a fixed iteration budget. |
| Redundancy elimination | "Neededness analysis failed" | 3 | Same bounded solver. |
| Unused globals | "Unusedglob: analysis failed"; "Unusedglob: reference to undefined global" | 3 | Bounded iteration; the undefined-reference case is an input invariant the front end establishes and the pass re-checks. |
| Debugging information | "Debugvar: analysis diverges" | 3 | Bounded iteration. |
| Mach generation (stack layout) | "Ill-formed Linear code"; "Too many spilled variables, stack size exceeded" | 1 and 2 | The typing check guards the output of the external allocator; the size check compares the frame, an internal quantity, with the pointer range. |
| Cminor generation | "Cminorgen: too many local variables, stack size exceeded" | 2 | The stack block for the locals kept in memory must fit the pointer range; which locals stay in memory is decided by the preceding pass. |
| Asm generation | register class and operand encoding messages; "code size exceeded" | 2 and 3 | Immediates, offsets and code size must be encodable; the register-class cases are input invariants. |
| Simplification of locals | "bad temporary" | 3 | An internal invariant on temporaries, re-checked. |
| RTL generation | errors of the generator's state monad on failed lookups | 3 | A well-formed input never triggers them; the proof that it does not is the missing or unexamined lemma. |
| Clight generation | no message in the source | not classified | The pass is partial by the type of its monad; no failing case was found in its source. |
| C#minor generation, initializers | typing and constant-expression messages of the C front end | input language | These checks define CompCert's C dialect; a program they refuse is outside the input language, so completeness relative to that language is unaffected. |

Two observations follow from the table. First, the passes applied with the total combinator (tail call elimination, renumbering, constant propagation, branch tunneling, label cleanup) are complete by their type, and no checker stands between them and their proof. Second, every partial pass outside the front end fails for reason 1, 2 or 3, and reason 1 appears exactly where an external algorithm is validated, which matches section 3: the register allocator, the block enumeration and the switch compiler are the places where CompCert trades completeness for a smaller proof.

## 7. Completeness is meaningful only relative to a source-level input language

Reason 2 shows that a completeness claim needs an input language defined by conditions on the source program alone. A condition that mentions a compiler-internal quantity is either circular or false. The workable discipline is: every rejection of a program is justified by a decidable source-level condition that the compiler's documentation states as part of its input language; a limit that depends on an intermediate representation is handled by falling back to a less demanding translation, as section 4 describes, and the fallback's effect on performance is stated separately from correctness. Under this discipline the completeness theorem reads "every program of the stated input language is compiled", the correctness theorem reads "every compiled program refines its source", and the performance claim is a third statement, measured rather than proved.

## 8. Limitations

The analysis treats a sequential, single-threaded language model; concurrency adds nothing to the computability argument but changes what refinement means. The classification of CompCert's passes rests on the error statements in the Coq sources and on the pipeline in the driver module of release 3.17; the proof scripts were not read, so a check that a proof already shows unreachable is still listed as a failure point in the table, and the division between reasons 1 and 3 in the register allocation and stack layout rows follows the comments in the source. Other releases of CompCert may place these checks differently.
