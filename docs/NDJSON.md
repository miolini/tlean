# Checking Lean NDJSON exports

Use the same native command for both Lean NDJSON and the legacy text format.

```sh
./build/tlean --check-export proof.ndjson
./build/tlean --check-export - < proof.ndjson
```

The checker reads one stream, even on a pipe. The first nonblank byte of the first line selects the reader. A left brace selects NDJSON. The filename and extension do not affect selection. An NDJSON stream needs a `meta.format.version` header and at least one checked declaration. Write one JSON object per line. CRLF and a final line without a newline are supported.

| Exit | Meaning |
| --- | --- |
| 0 | The checker accepted the stream. |
| 1 | A record is malformed, unsupported, or failed checking. A line number locates the first rejected record. A header without any checked declarations gets a separate diagnostic. |
| 2 | Incorrect usage, a file I/O error, or failure to allocate the export arena. |

A nonzero exit by itself says nothing about whether a proposition is true. Do not interpret an unsupported export as a counterexample.

## Coverage

The reader recognizes format versions `3.0.0`, `3.1.0` and `3.2.0`. The older versions use the `isReflexive` form of the inductive record. Version 3.2 uses `hasEta`, `hasLargeElim`, `hasProjections`, `isImpredicative` and `isK`. The new format can omit computation rules when large elimination is unavailable. The reader checks the minor premise count independently. See the [Lean 3.1 export format](https://github.com/leanprover/lean4export/blob/master/format_ndjson.md), [Lean 4.38 export writer](https://github.com/leanprover/lean4/blob/v4.38.0-rc1/src/LeanExport/Scan/Writer.lean) and [recursor construction](https://github.com/leanprover/lean4/blob/v4.38.0-rc1/src/kernel/inductive.cpp#L693-L700).

| Records | Supported forms |
| --- | --- |
| Names | Hierarchical string and numeric components, UTF-8 and JSON escapes. |
| Universes | Zero, parameters, successors, maxima and impredicative maxima. |
| Expressions | Bound variables, sorts, constants, applications, lambdas, dependent function types, lets, projections, natural numbers, strings, 3.2 byte arrays and metadata wrappers. Metadata shares the earlier term. |
| Declarations | Safe definitions, theorems and opaque declarations with bodies. The name list can include other members of the declaration group. A generated copy can retain the original singleton list if the generated name descends from the original through the module and hygiene markers and the ordered universe parameters, type and body are identical. When the copy comes first, the checker records the pair and requires a matching checked definition by the end of input. This does not allow the copy to use a later declaration in its type or value. A generated structure eliminator can use its parent inductive as the group. It must name the registered primary recursor under the generated suffix, match its universe parameters and type, and apply the minor premise to the projections of the major premise in order. A named accessor must be a checked transparent definition with the parameter arguments in order, the major premise as its last argument and the required projection under exactly the corresponding lambdas. Each body is checked using previously validated declarations. The reader checks theorem types are propositions. For format 3.0 or 3.1 the reader stores a checked theorem body separately. A single-constructor recursor that needs the fields of a proof can instantiate its head theorem at the supplied universes and reapply its arguments. The ordinary iota rule must still match. Other conversions leave these theorem bodies folded. This matches the [older kernel's treatment of theorems](https://github.com/leanprover/lean4/blob/v4.34.1/src/kernel/declaration.h). For format 3.2 theorems stay opaque under the [newer kernel rule](https://github.com/leanprover/lean4/blob/v4.38.0-rc1/src/kernel/declaration.h). Explicit opaque declarations stay opaque in all three formats. A missing body leaves the original constant in place. |
| Inductives | Single types and recursors, plus nonindexed mutual data, indexed mutual data without type universe parameters, closed mutual predicates with nullary constructors in 3.2, direct mutual relations with indices and nested recursion with data-valued or Prop-valued motives through checked `List`, `Array` and first-order unary containers. Data families also support recursion in the second parameter of a checked binary product. Format 3.2 also supports an indexed predicate under a checked dependent witness. Recursive fields must satisfy positivity. A checked nonrecursive structure can reduce by its projections. Values of a structure without fields compare equal when their fully applied types are convertible. |
| Logical primitives | `propext`, `Classical.choice` and `Quot.sound` require their exact names, types and dependencies. |
| Quotients | `Quot`, `Quot.mk`, `Quot.lift` and `Quot.ind` use the corresponding export kinds and checked signatures. Version 3.2 raises the quotient result universe to `max 1 u`, including in `Quot.sound`. |

The reader can reconstruct a proof for a safe, closed Boolean claim of the form `b = true` with no level parameters. It requires the checked equality and Boolean constructors. The ordinary definition checker infers the type of `Eq.refl true` and checks conversion to the claim, including the type of `b`. If conversion fails, the export fails. A successful check stores the result as an opaque theorem. This rule adds no trusted axioms and executes no external code.

The exporter can include an unused `sorryAx` declaration in a module. The reader checks its signature and keeps it outside the environment. It rejects every reference to the placeholder, even in an unused expression. The marker does not count as a checked declaration.

Other axioms, unsafe declarations, indexed mutual data with type universe parameters and general nested families are outside this subset. A complete standard library export can contain such records. The existing kernel also has bounded reduction and inference. This command does not establish acceptance of every official Lean module or independent soundness of the entire checker.

## Bounds and validation

* Name and level indices start at one. Zero denotes the anonymous name or level zero. Expression indices start at zero. All three sequences are dense. A reference must point to an earlier table entry. An anonymous constant or universe parameter reserves the final kernel name slot on first use. It cannot alias a named symbol. A binder or parent may use the raw index zero without reserving this slot.
* The reader allows at most 1 MiB per record, 65,535 value nodes and 64 nesting levels. It rejects duplicate keys and malformed UTF-8. String literals and string components of names may contain `\u0000`, including before the last character. The reader rejects raw zero bytes and zero escapes in keys.
* The NDJSON reader starts scope validation with 40,960 steps. A left-associated sum uses two application nodes per term. Inference and declaration type comparison start with 20,480 steps. Inference checks sibling arguments at the same child depth. A comparison of application prefixes spends a step per prefix and checks the corresponding argument at that depth. The binder stack has 8,192 slots. A `bvar` record can carry an index from 0 through 8,191. The declaration must bind that index at its point of use. The separate 4,096-token bound still applies to row structure. A lift or substitution that runs out of depth before reaching an empty node or certifying that no work remains sets the kernel error flag. The stream checker starts conversion with 2,048 steps per weak head pass and allows at most 64 passes. If a closed arithmetic application runs out of steps while evaluating an operand, the checker can leave that application folded for a later pass. Open terms keep the ordinary definition available. A further pass requires a budget event, a nonzero expression and no kernel error. If the root stays unchanged and the expression is closed, the checker can increase the depth once to 8,192. An unchanged root at that depth stops the loop. After matching supplied arguments to the lambdas of a transparent definition, the checker can reduce a closed body before comparing the final argument. This affects conversion order only. When two structures come from different functions, a projection of the last bound argument can reduce before comparing the structures. When both use the same function, the checker can compare its arguments first. Exhausting the passes still requires comparison of the resulting terms. The cache includes positive budgets below 32. A cached failure or incomplete reduction may serve only a call with the same budget. A complete result can serve other budgets. Individual transformations and level checks have separate limits.
* If the checker cannot infer the type of a neutral structure being eliminated, the enclosing reduction is incomplete. Its cached result can only be reused at the same depth. A deeper attempt must infer the type and check the structure owner before using projections. The same depth restriction applies to proof elimination if the checker cannot infer the type of the major premise or of the candidate constructor. A deeper attempt must still compare both types before reducing.
* Each reduction cache slot holds two candidates. Each candidate uses 28 bits for the expression ID and four bits from the structural hash. A hash mismatch rules out a candidate. Matching bits still require a nonzero live ID, a defined node, the same tag and all three payload fields.
* String and byte-array expansion checks the empty list and each new suffix from right to left. Each inference has a 512-step bound. The final wrapper must still check at the expected type. A failed suffix prevents publication.
* When creating an application, the allocator combines only the function and argument summaries. Both child IDs must precede the new node. A missing scope bound stays unknown, and both children must satisfy the constant bound.
* Substitution handles a variable directly after the scope and fuel checks. Local variables retain their index, substituted arguments are lifted under the surrounding binders and outer indices decrease by the number of arguments. Only compound substitutions use the memo table.
* For a streamed `let`, inference checks that the annotation is a type and that the value has that type. If there is room for a fresh binder, a theorem row starts an abstract trial at 8 consecutive bindings. Other rows can start at two bindings. The scan counts the current binding and follows at most 7 `let` bodies. An active trial can continue with a shorter chain. Outside a trial shorter chains use direct substitution. The row kind only selects the evaluation order. The checker still validates the body and requires a theorem's type to be a proposition. A successful trial substitutes the value in the inferred result type. A trial can take one head reduction pass of depth 16 per comparison. A theorem row allows at most 32 further comparison levels. Other rows allow at most 8. Each limit also respects the remaining fuel. This bound does not limit structural inference. A body that needs the actual value or a larger comparison budget gets the original check after substitution, with further trials disabled during that check. Allocation errors still reject the declaration.
* When comparing a signature, the checker can encounter distinct copies of a `let` under an application. Matching `let` nodes require the declared types, values and bodies to match recursively. The three checks use the same remaining depth. A successful comparison is cached only after all three pass.
* A closed recursor application with arguments after its major premise can run in a loop when the remaining depth exceeds 96. This path uses the registered recursor rule and the existing substitution operations. It takes up to 32 arguments at a time, consumes a lambda prefix and reapplies the remaining arguments in source order. With initial depth `d`, the loop has at most `8 * (d - 16)` turns. Nested calls get smaller depth. A miss falls back to ordinary reduction. Exhaustion still signals an incomplete result. The checker must compare the resulting terms.
* An NDJSON stream can contain up to 8,388,607 nonzero dictionary entries for names. The kernel has 2,097,151 usable name slots, including any reserved anonymous slot. It assigns slots on demand for declarations, references, universe parameters and recognized built-in names. A namespace prefix or binder spelling alone needs no slot. Duplicate detection includes every dictionary entry, even those without a slot. The legacy reader keeps its limit of 2,097,151 nonzero names. Both formats support 524,287 nonzero levels and 134,217,727 expression entries. A reference must identify an earlier committed expression. The legacy reader rejects out-of-range indices before decimal accumulation can alias an existing entry. Its `#EN` literal and `#NI` name component accept unsigned values through 2^64 - 1. Numeric name components fit 32 bits. Each lowered row has at most 4,096 numeric tokens. Binder indices and count fields are below 4,096.
* The `natVal` field is a canonical decimal string of up to 4,096 digits. Larger-than-word literals use a table with 524,288 slots for distinct decimal prefixes. A full table or an exhausted search rejects the input. The checker compares these literals exactly. Successor, addition, truncated subtraction, multiplication, division, remainder, powers and the Boolean equality and order tests can use decimal arithmetic when the word reducer cannot represent an operand or result. When comparing a word literal with a constructor, conversion checks the registered constructor and its empty universe list. A successor comparison continues on its argument and the predecessor of the literal. A recursor exposed by unfolding the function in an application can reduce against the original argument. A recursor can inspect the predecessor of a wide literal, including the transition back to a word. A power with base zero or one has a constant-size result. With checked `Nat.pow` and `Nat.mod` equations, word base and exponent, and a divisor from 1 through 2^32, the checker can compute the remainder by squaring without constructing the power. For other powers the decimal path handles word bases with exponents up to 128. Larger exponents and wider bases use repeated squaring on 32-bit limbs. For bases greater than one, a materialized result requires an exponent below 33,554,432 and sufficient scratch space. A closed power with a wider exponent stays folded when the checker cannot represent its value. A shift by a word count can produce an intermediate value wider than 4,096 digits.
* Intermediate natural values can occupy up to 1,048,576 little-endian 32-bit limbs. Beyond 38 decimal digits the checker converts natural literals and results to limbs. If the average run has at least eight limbs, a table of 4,194,304 slots stores the preceding run, the end position and the repeated limb. Otherwise an immutable record holds the length and two limbs per 64-bit word. An odd final pair has a zero high limb. The packed table has 1,048,576 index slots and 805,306,368 payload words. A hash selects the first of at most 4,096 probes. Reuse requires an exact length and payload match. A failed search or allocation rejects the stream. The checker can shift these values, compute their successors, predecessors, sums, truncated differences and products, and compare them for equality or order. Division by zero gives zero and the remainder is the dividend. Divisors from 1 through 2^32 use at most one pass over the dividend. A larger word divisor permits a bitwise remainder scan. General division subtracts the largest shifted divisor that fits at each step. A product needs scratch space for both operand lengths plus one limb. Smaller results return to the word or decimal encoding. A right shift by at least 33,554,432 bits gives zero for any representable value. A nonzero left shift by that amount stays folded. Table or scratch exhaustion rejects the stream. The input limit on decimal literals still applies.
* The checker decodes `strVal` as Unicode scalar values. It stores an escaped zero as byte 255, which cannot occur in validated UTF-8. The literal reader restores scalar zero before building the checked list. Name lookup hashes and compares the full encoded component, including everything following the marker. The `byteArrayVal` record requires an even length and lowercase hex digits. Both need the corresponding checked list and conversion definitions. The reader checks the expanded term in the kernel and stores its type, expansion and entire decoded sequence. Literal comparison checks every element. General reduction can open the expansion. The kernel's type inference depth also bounds the expanded list.
* For a single inductive declaration whose result is an abbreviation, the checker first infers the original type. It exposes up to 512 outer binders and a final sort by weak-head reduction. It checks that the expanded type has a sort and is definitionally equal to the original. The number of parameters and indices must match the full telescope. The expression table retains the original type. Mutual declarations still require explicit binders and a sort.
* Projection inference reads the receiver type from right to left, up to 16,384 parameters. The remaining head must be the declared structure and the number of arguments must match its parameters. The checker substitutes parameters in declaration order before substituting any preceding fields. The other limits on inductive declarations and fields still apply.
* Constructor domains use the parameters and earlier fields in scope. A field's universe must fit the result universe except for impredicative declarations (predicates in older exports). Check the constructor result's family, levels, parameters and indices. For legacy predicate elimination into a higher universe, each non-proof field must appear directly among the indices.
* For universe bounds and 3.2 conversion, try a structural comparison first. A stuck `imax` can split on one parameter at a time. Both zero and successor specializations must establish the inequality, with at most 16 splits along a path. Legacy conversion keeps the structural comparison.
* In 3.2, two inhabitants of a unit-like type compare equal only after the types agree. This includes functions returning a unit-like type, and eta-enabled records whose fields are proofs or themselves unit-like. A constructor or recursor missing arguments can be compared under the missing binders. A K reduction checks the instantiated constructor type against the actual major, including the indices.
* For a single 3.2 inductive, the result sort, number of constructors, fields and indices constrain the requested capabilities. Projections and eta require separate authorization. Impredicative types must live in Prop and cannot eliminate into a higher sort. K requires a single fieldless constructor in Prop. The motive result sort and recursor universe parameters must agree with the elimination level.
* A single inductive recursor must have the owner's `rec` name. Its equations must apply the correct minor premise to the constructor fields in order. For a recursive field, the recursive call must use that field, applied to its local arguments, with indices from the field type. Field domains account for the motive and minor binders and may reduce a transparent wrapper. If a field application fails the structural positivity check, the checker can retry on its reduced head. The same positivity test still applies to the exposed type. This retry cannot occur in a function domain or in an arbitrary application argument. Recursor equations use the reduced result family and indices.
* A nonrecursive product must have two universe parameters, two type parameters, no index and one constructor. The type must return `Type (max u v)` for parameters `A : Type u` and `B : Type v`. The constructor must take an `A` and a `B` in that order and return the product of the same parameters. The checker compares the exact signatures, including universe arguments. Only the second parameter can contain the recursive occurrence. A nested recursor must use the corresponding field in its recursive call.
* A nonrecursive three-parameter sum can hold a pair of its first two parameters, a single value of its last parameter, or no data. The checker requires those three constructors in order, no indices, three universe parameters and result universe `Type (max (max u v) w)`. It checks the complete constructor signatures, including each result spine. Only the last parameter can contain the recursive occurrence. The outer function and the first two arguments still undergo the negative occurrence check.
* A nonrecursive data type with one constructor can wrap a list of its parameter or a list of pairs of its two parameters. Each parameter has its own universe. The checker requires a checked list and, for the binary shape, a checked product. It compares the full family and constructor types. Only the final parameter can contain the recursive occurrence.
* A checked key-dependent tree can be the field of a map with a comparator. The tree needs two constructors. Its branch contains a natural size, a key, a value at that key and two uniform subtrees. The leaf is empty. The indexed wrapper must store exactly that tree, and the outer map must use the indexed wrapper at a constant value family. The comparator type must use only the key and a closed result, with optional constant annotations. The checker permits recursion in the value of the fully applied outer map. The key and comparator stay forbidden.
* A nonrecursive sum with one parameter `A : Type u`, result `Type u` and no indices can have any number of constructors within the group limits. Each field must have type `A`. The checker compares each result with the same family applied to `A` at universe `u`. A field containing a function of `A` fails this check.
* A single data family with one or two type parameters and no indices may use closed constants, the parameters, previously checked unary containers and functions with a constant domain. The field scan has depth 48. Only unary self applications with the unchanged parameter and universes are allowed. Every constructor must return the declared family on its parameters in order. This rule covers monomorphic types in `Type` and types with one universe per parameter. It exposes the single parameter or both parameters after the checks. For a binary declaration the checker inspects the first argument separately from the head, then the final argument. A potential recursive occurrence in the head still fails.
* A custom container can support nested recursion when it has one parameter, no indices or level parameters and type `Sort u -> Sort u` at a fixed universe. A field must be the parameter or a family in the same block applied to that parameter. The result must preserve the parameter. Every member must pass before the block can justify a nested occurrence. A separate check validates each nested recursor.
* For a closed nested 3.2 block without large elimination, the single direct family is closed, has no parameters or indices and lives in `Type` or `Prop`. The auxiliary families use previously checked monomorphic unary containers. Each field must be one of these families or the direct family. The minor lists all the fields followed by one induction hypothesis per field in order. Its conclusion must apply the right motive to the corresponding constructor and fields.
* An indexed predicate in 3.2 can have one parameter, a closed index type `I`, closed result indices and no level parameters. Its nested fields must have the form `W I (fun i => F a i)`. The checker first validates `W` as a previously admitted inductive predicate with two parameters and a single constructor taking an index and evidence at that index. The lambda domain must contain no member of the group. Its body must pass strict positivity. The reader checks both Prop-valued motives, each direct constructor, the witness minor and the two distinct recursor tails. This case has no large elimination and no computation rules.
* A directly recursive block of relations may have up to 31 shared parameters and 0 to 31 indices per family, at most 32 in combination. It must have no universe parameters. The checker compares parameter domains, index domains, the proof argument and the Prop-valued motive. Each recursive field can take up to 31 arguments whose types contain no member of the block. Each minor premise binds the constructor fields and then the induction hypotheses in field order. The checker verifies all parameters and indices of the recursive occurrence. Each hypothesis applies the recursive field to its local arguments in order. The conclusion uses the declared result indices and the constructor applied to its parameters and fields. The shared binder count must be below 127 and its sum with twice the field count below 256. Format 3.1 also requires the exact recursive calls and consistent `isReflexive` flags. Format 3.2 omits those equations and retains all minor premises. Nested occurrences remain outside this rule.
* For a nonrecursive 3.2 block of closed predicates with no large elimination, each family has sort `Prop` and every constructor is nullary. All members must agree on `isImpredicative`. The recursors take no level parameters. Each motive returns `Prop`. Each minor must apply its family motive to the corresponding constructor, in order, even though there are no computation rules.
* For direct mutual data with an indexed first member, no universe parameters on the types and one elimination universe on each recursor, the checker uses the same parameter, index and field bounds as direct relations. Motives return the sort of that elimination universe. Every constructor requires a computation rule in both formats. Each recursive call must use the corresponding recursor with the same elimination universe, parameters, motives, minors, indices and major premise.
* A grouped block has fewer than 128 motives and fewer than 128 constructors. Outside the direct relation and indexed data rules above, the shared parameters, motives and minors together with the fields of any rule must fit 127 binders. Type headers in the group can refer to earlier declarations. The checker validates each constructor against its owner and checks positivity across the group. In a 3.2 group, only a type with one constructor, no indices and the projection flag can expose its fields. This does not enable eta. For each recursor it checks the shared domains, the motive and major, then type-checks each rule against its constructor result. Recursive calls use fields with the shared prefix. A recursive function field may introduce lambdas. The checker matches their domains with the field type, verifies each local argument in order and adjusts the field and prefix indices for those binders. No rule reduces until the whole block passes.
* An auxiliary recursor can eliminate a nonrecursive structure with a checked eta rule. For a neutral major, the checker reads the type of that major, verifies the owner and parameter count, and replaces the type head with the registered constructor. It keeps the universe arguments and applies the original parameters followed by field projections in order. A missing rule, a missing certificate or an unmatched type leaves the major unchanged.
* Name lookup compares the parent, component kind and all decoded bytes or the full numeric value. Different names can share a hash bucket. The stream has 128 MiB of byte storage including string terminators.
* The reader recognizes the exact compact layouts for applications, lambdas, dependent function types and constants without level arguments. The shortcut checks each byte of the fixed punctuation, names and binder information, all decimal fields and the final length. A mismatch restarts the ordinary JSON parser on the unmodified line. Both paths submit the same expression tokens for kernel processing.
* The file reader consumes 64 KiB blocks. It copies eight bytes at a time while the batch contains no newline, fits the record and leaves at least one byte in the block. The scalar path handles every newline, the end of a block and the final record. A record may cross any number of block boundaries within the record limit. The stdin reader uses the same record checks.
* After checking a definition, theorem or opaque declaration, the reader may reclaim more than 256 temporary expression slots. The saved type, definition value and any retained theorem body must precede those slots. Level and parameter lists stay allocated. A release advances the conversion generation and takes a new type stamp after the last binder stamp.
* The kernel reserves roughly 22 GiB of virtual address space. On Linux it requests a private anonymous mapping with [MAP_NORESERVE](https://man7.org/linux/man-pages/man2/mmap.2.html). This permits the sparse columns to share a small physical memory budget. The flag does not guarantee that a later write will have enough memory. [Strict overcommit accounting](https://docs.kernel.org/mm/overcommit-accounting.html) ignores it. A failed allocation or unmap returns exit code 2. Other systems use zero-filled allocation. Its caches start with 2,048 slots per table and grow after 4,096 and 65,536 expression records, up to the capacity of each table. A multi-argument contraction can also select the largest table prefix when intermediate expressions bring the arena frontier to 65,536. The next declaration boundary restores the input-based choice. Every lookup checks the stored key. Lifting, substitution of one or more terms and universe substitution each use five consecutive words per cache slot. Weak head reduction and type inference each use three. The core weak head cache has 1,048,576 three-word rows (24 MiB) after the string edge table. The stream instead uses a separate array after the packed magnitude payload. It uses 2,048 or 8,192 rows for short streams and up to 16,777,216 rows (384 MiB) for the large prefix. Pages become resident on demand. Consecutive expression identifiers select consecutive rows modulo the active power of two. A collision can evict a row, and reuse still requires a matching expression, generation and reduction budget. One expression rebuild slot can hold two 32-bit identifiers. A lookup checks each candidate against the live allocation frontier, definition bit, constructor tag and all three payload words. On a miss the new identifier replaces the oldest candidate. The largest input-based prefix starts with 524,288 rebuild slots. It uses up to 4,194,304 slots when the expression allocation frontier reaches 131,072. Rewinding the frontier can shrink the active prefix without changing the hit check. The conversion cache includes the arena generation and a fresh binder identifier. Popping a binder restores its parent identifier. A saturated identifier disables further open-context hits. A closed term can share its type across contexts in the immutable stream. On Linux the reader requests base pages on the aligned interior of the sparse allocation using [MADV_NOHUGEPAGE](https://man7.org/linux/man-pages/man2/madvise.2.html). The OS can ignore the hint without affecting checking.

Lean 4.34.1 can compile the guards of the natural division and remainder workers to two nested `Decidable.rec` applications. To use the arithmetic reducer the reader checks both recursor headers and their two constructor rules, the comparison through `Bool.rec`, and the negative and positive paths through both decisions. It still checks the entry, zero, base and step equations of the workers. A shape mismatch leaves ordinary kernel reduction in charge.

The reader passes declarations to the existing native export checker. It validates parameter scope, declaration shapes and reference bounds. It registers the primitive natural number and equality constructors only after checking the inductive block and matching its signature. It enables the closed numeric reductions for `Nat.add`, `Nat.mul`, `Nat.sub`, `Nat.pow`, `Nat.beq`, `Nat.ble`, `Nat.shiftLeft` and `Nat.shiftRight` after checking their signatures and their defining equations on fresh variables. The shift equations must return the input at count zero. At a successor, the left shift must double the input before the recursive call and the right shift must divide the previous result by two. These checks require the registered multiplication or division operation. For `Nat.div` and `Nat.mod`, it also checks the worker telescope, both Boolean cases, the initial recursion counter and the decreasing call. The remainder wrapper must handle zero and small dividends correctly. For the decimal representation, long division consumes digits from most to least significant and subtracts the divisor at most nine times per digit. Division by zero returns zero and the matching remainder is the dividend. For `Nat.land`, `Nat.lor` and `Nat.xor`, the checker verifies the Boolean truth table and the worker on fresh variables. It checks the initial counter, the two zero cases, the low-bit test and each output branch, including both recursive arguments and the preceding counter. Once registered, these operations apply to words or to aligned 32-bit columns with zero extension. A different definition with the same name retains its ordinary reduction rules. Equality conversion can regroup universe maxima when the checker establishes a bound in both directions. It distributes successors over maxima and simplifies trivial impredicative maxima when inferring function sorts. It bounds two impredicative maxima by checking both argument pairs. It also cancels a successor on each side of a bound inside a maximum and reduces `imax 1 u` to `u`. A proven lower bound of one on `v` allows `imax u v` to reduce to `max u v`, including when `v` is a maximum.

Weak head reduction can substitute up to 32 arguments in a single pass when it exposes a matching sequence of lambdas. Substitution preserves outer variables under any remaining binders. If a lambda is hidden, evaluation continues with ordinary reduction.

Checked application inference verifies each argument against its instantiated domain. During conversion the checker can recover an existing term's type by substituting a block of arguments into the codomain. The recovery cache checks both the arena generation and the scope of the expression. A recovered result never enters the checked type cache.

For a projected recursive function with a natural index, the checker can traverse a run of at least eight applications of the same constructor. It first reduces one symbolic step with fresh variables for the head, tail and predecessor. Only a residual with the identical worker and projection applied to that tail and predecessor permits the traversal. A different index expression, a changed worker, a different constructor or an incomplete trial stops this shortcut. Ordinary reduction checks the remaining application. This rule applies in ordinary reduction and when searching for a held constant.

For two applications of the same recursor at its major premise, the checker can compare the major arguments before comparing the motives and minor premises. It still requires both comparisons for congruence. A miss before reduction leaves normal conversion and the selected branch available.

When a transparent definition projects its last argument, the checker can reduce the projection before comparing the records. For two records made by the same transparent definition, it does this only when both applications have at least two arguments and the prefixes before the last arguments differ. An identical prefix or a single argument retains the usual congruence check. The checker also compares the records first when both final arguments are applications of the same named head. Either route must establish conversion.

A projected binary predicate can be reduced before comparing the structures that supply it when its first inputs are distinct applications. For a projected binary operation whose result is a bound variable, the checker first tries reduction if the structures that supply the operation have different expression identifiers and both pairs of inputs match. With a shared structure it compares the folded applications first, even when the constants have distinct identifiers. Each pair must be identical or have the same named head and the same last two arguments. The complete results must still compare equal, including any effect of different implicit parameters.

For other transparent projections that return a function, an application prefix can already include an argument to that function. The checker considers the complete expression first if the field accepts a function or its second binder has an application as its result type. At least one of the two arguments must be an application that exhausts the 160-node traversal budget. The other argument may be a distinct application of that size, a bound variable or a smaller application. For a smaller application, both heads must name different transparent definitions with bodies and one application must occur as the penultimate argument of the other. When both applications use the same point and both function arguments have the same transparent producer, the checker compares the prefixes first. A matching projection or a shared point is insufficient to accept a term.

When trying to unfold a definition at the head of an application, the checker measures each argument only after the function reduces to a lambda. An unsuccessful trial returns to ordinary conversion.

A recursor and a transparent wrapper can have the same head after one unfolding. If the wrapper body fits the 160-node traversal budget and exposes that recursor under its lambda prefix, conversion can substitute the universe arguments and contract up to 32 applications before reducing the major premise. It compares the full result, including the branches and any extra arguments.

When only one application has a named head, conversion can contract a lambda prefix on the other side before unfolding the named function. This path checks two to 32 arguments, reapplies any remaining arguments in order and compares the entire result. The ordinary comparison remains available on a miss. When both heads are unnamed and the function prefixes differ, the checker can also contract eligible lambda prefixes on both sides. It leaves other operands intact. At least one side must change, both results must be valid and the complete applications must still compare equal.

When checking a dependent function type, the checker keeps the domain binder in scope while inferring the codomain and reducing its inferred type to a sort. It restores the previous context on success and failure.

Lambda and dependent function comparisons check the domains in the current context. They compare the bodies under a shared binder only after the domains agree.

For a shared transparent head with a final lambda on each side, conversion can reduce both complete applications for up to 32 steps before comparing their arguments. This can avoid evaluating an unused branch. The trial succeeds only if both reductions return the same nonzero expression ID with no kernel error. Otherwise the usual comparison still runs. A beta step requires an immediate lambda in function position. A lambda passed as an argument does not satisfy this condition.

Before searching the bodies of two different transparent definitions, conversion can compare their result types. Proof irrelevance applies only if the checker recovers both types, verifies that each is a proposition and establishes definitional equality of the two complete types. A failed trial leaves the usual reduction path available. Argument checking is unchanged.

When two applications have the same constructor of a proposition, the stream checker can try proof irrelevance before comparing their fields. It also tries this rule for different definition heads, including opaque declarations. Only heads with two available bodies can enter the paired unfolding search. The checker tries proof irrelevance for applications of the same definition if one is the third argument from the end of the other. This occurs when a proof is transported along two equalities. It must recover both types, check both proposition sorts and establish that the types are convertible. A miss leaves the ordinary comparison in place. For example, two proofs of the same existential can use different witnesses. Elements of a subtype still need equal data.

When two applications have different transparent heads, the checker can reduce one while keeping the other head folded. The same kernel conversion procedure compares the complete resulting applications, including proof arguments. At a matching head, the checker can reject two sums with the same base and unequal offsets. Both sums must expose the registered monomorphic `Nat.add`, the base must have the same expression ID and each offset must reduce to a word literal. A failed test leaves the ordinary comparison in place. When the constant heads still differ, the stream checker reduces the complete applications before trying to compare partial functions. When constant heads agree, the stream checker can compare their prefixes by matching argument pairs and checking the constants with their universe lists. A failed prefix match leaves the complete terms for reduction. The stream checker starts declaration conversion with the inference depth. Internal comparisons can start with a smaller budget. This targeted reduction keeps its target in a call parameter and leaves the ordinary weak head cache unchanged for that call.

[PROVED: Lean 4] The indexing, stream, signature, universe and positivity lemmas are listed in the [traceability matrix](TRACEABILITY.md). These lemmas do not prove equivalence of the entire reader with the official exporter. The independent Stage 0 `tlean-emit --check-export-spec` command remains a reference for legacy text only.

## Regression tests

Run `make verify` from the repository root. For a focused rerun after both stages are built, run `bash tests/cli_ndjson.sh tlean tlean_stage2`. The suite produces fresh exports with the pinned Lean toolchain, then exercises valid and mutated inputs over files and stdin. The tests also exercise legacy exports and both inductive layouts. The version 3.0 fixture uses a synthetic header on the common subset.

Lean 4.38.0-rc1 produced `tests/ndjson/Certificate38.ndjson` with `leanexport Certificate -- Certificate` and `tests/ndjson/Duplex38.ndjson` with `leanexport Duplex -- Duplex`. The SHA-256 digests are `c93701d01aadeee06cafeaecaed056ca0f48669a336ed7896f34afd57db4a45d` and `edb2c9b40350fce2e3e3ff157b1ffc103f6dd8cbf6738dfccae3d49d4f6a6e91`, respectively.

```lean
prelude
import Init
inductive Certificate (α : Type) : Nat → Prop where
  | origin : Certificate α 0
  | fromWitness (h : ∃ n, Certificate α n) : Certificate α 1
```

```lean
prelude
import Init
inductive Packet {X : Sort u} (p : X → Prop) : Prop where
  | mk (x : X) (h : p x) : Packet p
inductive Duplex (α : Type) : Bool → Prop where
  | start : Duplex α false
  | joint (u v : Packet (fun i => Duplex α i)) : Duplex α true
  | leaf : Duplex α true
```

`tests/ndjson/LegacyProof34.ndjson` comes from Lean 4.34.1 with lean4export 3.1.0. Its SHA-256 is `3cb5345816859a18865764e8ed180c9778807287ba3e82e70f1bf8e46997ec8b`. Save this kernel test as `LegacyKernel.lean`.

```lean
import Lean

theorem givenPair : True ∧ True := ⟨True.intro, True.intro⟩
def readPair (h : True ∧ True) : Nat :=
  And.rec (motive := fun _ => Nat) (fun _ _ => 7) h
def expectedPair : Prop := readPair givenPair = 7

open Lean in
run_elab do
  let proof := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) (mkNatLit 7)
  addDecl (.thmDecl { name := `pairKernel, levelParams := [], type := mkConst ``expectedPair, value := proof })
```

```sh
lean -o LegacyKernel.olean LegacyKernel.lean
LEAN_PATH=. lean4export LegacyKernel -- pairKernel > LegacyProof34.ndjson
```

The proof of `expectedPair` requires reduction through `givenPair` in Lean 4.34.1. Changing that theorem to `opaque`, proving reflexivity at 8, or assigning the final theorem the data type `Nat` gives three independent negative controls. Lean 4.37 can also eliminate a neutral proof of this conjunction through its separate structure rule. This fixture tests the 4.34.1 behavior.

`tests/ndjson/Decision34.ndjson` comes from Lean 4.34.1 with lean4export 3.1.0. Its SHA-256 is `9190018ea5eb421ce6ea68cb58649ab6795f7389d6ad2d1863ad6f5e9022faa3`. Save the following declarations as `LegacyDivision.lean`.

```lean
theorem decisionDiv : 9876543 / 97 = 101820 := rfl
theorem decisionMod : 9876543 % 97 = 3 := rfl
```

```sh
lean -o LegacyDivision.olean LegacyDivision.lean
LEAN_PATH=. lean4export LegacyDivision -- decisionDiv decisionMod > Decision34.ndjson
```

The negative tests change each result, each worker body, the comparison and a decision rule in separate copies.

`tests/ndjson/Evidence38.ndjson` comes from Lean 4.38.0-rc1 with `leanexport Evidence -- Evidence`. Its SHA-256 is `a930e3c4bc0b9a0c82cc22e22fb85026567eab7b73e1944f93e7819225ab9f9e`.

```lean
prelude
import Init.Prelude
inductive ProofCell (p : Prop) : Prop where
  | mk (h : p)
inductive Evidence : Prop where
  | basic
  | step (c : ProofCell Evidence)
```

`tests/ndjson/Related38.ndjson` was exported by Lean 4.38.0-rc1 with `leanexport FoldedNew -- Related`. Its SHA-256 is `87edd807cd5ef9396fdfe0e89ce2bce4f0859f3824b6611471746dd0f7f8e9d4`.

```lean
universe u
abbrev FramePairNew (A : Type u) := (Nat → A) → (Nat → A) → Prop

inductive Related (A : Type u) (p : A → Prop) : FramePairNew A where
  | intro (x y : Nat → A) : p (x 0) → p (y 0) → Related A p x y

theorem relatedSelf (A : Type u) (p : A → Prop) (x : Nat → A)
    (h : p (x 0)) : Related A p x x := .intro x x h h
```

`tests/ndjson/Links38.ndjson` was exported by Lean 4.38.0-rc1 with `leanexport ParameterLinks -- LeftLinks`. Its SHA-256 is `9ff6b8daf825960846e5f738427be87a8f3482a040046c96255161c32acfaeaa`.

```lean
mutual
  inductive LeftLinks (n : Nat) : Nat → Prop where
    | base : LeftLinks n n
    | cross {m : Nat} : (∀ _ : Nat, RightLinks n m) → LeftLinks n m
    | step {m : Nat} : RightLinks n m → LeftLinks n (Nat.succ m)
  inductive RightLinks (n : Nat) : Nat → Prop where
    | back {m : Nat} : LeftLinks n m → RightLinks n m
    | both {m : Nat} : LeftLinks n m → (∀ i (_ : Nat), LeftLinks n i) → RightLinks n (Nat.succ m)
end

theorem linksCross (n : Nat) : LeftLinks n n := .cross (fun _ => .back .base)
```

`tests/ndjson/Relations38.ndjson` was exported by Lean 4.38.0-rc1 with `leanexport MarksNew -- seenOne`. Its SHA-256 is `d35dd7bb837c0d7405b68683e760b892ec5dcd753324a0c536cbeb5693a83101`.

```lean
mutual
  inductive SeenPoint : Nat → Prop where
    | first : SeenPoint 0
    | cross {a b : Nat} : JoinedPair a b → SeenPoint b
  inductive JoinedPair : Nat → Nat → Prop where
    | same {a : Nat} : SeenPoint a → JoinedPair a a
    | next {a b : Nat} : JoinedPair a b → SeenPoint b → JoinedPair a (Nat.succ b)
end

theorem firstJoinedPair : JoinedPair 0 0 := .same .first
theorem seenOne : SeenPoint 1 := .cross (.next firstJoinedPair .first)
```

`tests/ndjson/Witnesses38.ndjson` was exported by Lean 4.38.0-rc1 with `leanexport Witnesses -- Ready`. Its SHA-256 is `824413a7207985234c3f7bdc8b24073f64fc6149a14f51b149d30c08a4e476ca`.

```lean
prelude
mutual
  inductive Present : Prop where
    | seen
    | heard
  inductive Ready : Prop where
    | now
end
```

`tests/ndjson/Group38.ndjson` comes from Lean 4.38.0-rc1 with `leanexport Group38 -- stampBeta stampAnon`. The tests remove projection permission, request projections on a type with two constructors, duplicate the anonymous declaration and change its value.

```lean
import Lean
open Lean

mutual
  inductive Stamp where
    | mk : Bool → Stamp
  inductive ChainNode where
    | nil : ChainNode
    | more : Stamp → ChainNode → ChainNode
end

run_cmd do
  let ty := mkConst ``Stamp
  Elab.Command.liftCoreM <| addDecl <| .defnDecl {
    name := `Stamp.value
    type := mkForall `s .default ty (mkConst ``Bool)
    value := mkLambda `s .default ty (.proj ``Stamp 0 (.bvar 0))
    levelParams := []
    hints := .regular 1
    safety := .safe
  }

theorem stampBeta (x : Bool) : Stamp.value (.mk x) = x := rfl

run_cmd do
  Elab.Command.liftCoreM <| addDecl <| .defnDecl {
    name := .anonymous
    type := mkConst ``Bool
    value := mkConst ``Bool.false
    levelParams := []
    hints := .regular 1
    safety := .safe
  }
  let b := mkConst ``Bool
  let lhs := mkConst .anonymous
  let rhs := mkConst ``Bool.false
  Elab.Command.liftCoreM <| addDecl <| .thmDecl {
    name := `stampAnon
    type := mkApp3 (mkConst ``Eq [.succ .zero]) b lhs rhs
    value := mkApp2 (mkConst ``Eq.refl [.succ .zero]) b rhs
    levelParams := []
  }
```

`tests/ndjson/Eta38.ndjson` comes from Lean 4.38.0-rc1 with `leanexport Eta38 -- markK smallUnique smallMap selectEta caseEta markEta`. Its SHA-256 is `1984ee24cd47d7df317d444354e62c7a639205fc8d620d4680af6fc57be37042`. The two unit-like declarations use the official kernel's `addDecl` directly, since the elaborator does not identify those neutral terms.

```lean
import Lean
open Lean

inductive MarkEq {α : Type} (x : α) : α → Prop where
  | same : MarkEq x x

theorem markK (p : MarkEq 0 0) :
    MarkEq.rec (motive := fun _ _ => Nat) 7 p = 7 := rfl

structure Small where
  point : Unit
  cert : True

run_cmd do
  let s := mkConst ``Small
  let n := mkConst ``Nat
  for (name, ty) in [(`smallUnique, s), (`smallMap, mkForall `_ .default n s)] do
    let eq := mkApp3 (mkConst ``Eq [1]) ty (.bvar 1) (.bvar 0)
    let pf := mkApp2 (mkConst ``Eq.refl [1]) ty (.bvar 0)
    Elab.Command.liftCoreM <| addDecl <| .thmDecl {
      name, levelParams := []
      type := mkForall `x .default ty (mkForall `y .default ty eq)
      value := mkLambda `x .default ty (mkLambda `y .default ty pf) }

structure Select where
  fetch : Nat
  cert : True

theorem selectEta (f : True → Select) :
    Select.mk ((f True.intro).fetch) = f := rfl

theorem caseEta (f : Nat × Nat → Nat) :
    Prod.rec (motive := fun _ => Nat) (fun a b => f (a,b)) = f := rfl

theorem markEta (f : (0 : Nat) = 0 → Nat) :
    Eq.rec (motive := fun _ _ => Nat) (f rfl) = f := rfl
```

`tests/ndjson/Guards38.ndjson` comes from Lean 4.38.0-rc1 with `leanexport GuardEx -- imaxAbsorb imaxNested imaxSame imaxPair GuardedPair`. Its SHA-256 is `0b3f2cda5f669ef1c6c682a976a4af6add88e176812c63fa2a750ed7833a505d`.

```lean
universe u v w
def imaxAbsorb (_a : Sort u) (_b : Sort v) (α : Sort (imax u v)) : Sort (max (imax u v) v) := α
def imaxNested (_a : Sort u) (_b : Sort v) (_c : Sort w) (α : Sort (imax u (imax v w))) : Sort (imax (max u v) w) := α
def imaxSame (_a : Sort u) (_b : Sort v) (α : Sort (imax u v)) : Sort (imax (imax u v) v) := α
def imaxPair (α : Sort (max (imax (u+1) u) 1)) : Sort (u+1) := α
structure GuardedPair (_a : Sort u) (_b : Sort v) : Type (max u v) where
  value : Sort (imax u v)
```

`tests/ndjson/Or38.ndjson` is the unmodified Lean 4.38.0-rc1 export of `theorem ifOr (P Q : Prop) (p : P) : P ∨ Q := Or.inl p` from a module named `Examples`, selected with `leanexport Examples -- ifOr`. It has two minor premises and no computation rules. Its SHA-256 is `735fbadf404b625db46f4db15e115e4478533a18a5e8af128fd53c2cce6f12fe`.

`tests/ndjson/Quot38.ndjson` is the Lean 4.38.0-rc1 export from `leanexport Init.Prelude -- Quot.sound`. Its SHA-256 is `3d8582ef88713e6ff42f6e8539e409a7b8268982007098bb7e92ade2e459c294`. `tests/ndjson/Bytes38.ndjson` holds the output of `leanexport Lit38 -- sameBytes` with the same toolchain. The SHA-256 is `628611edd3e9eceaa76fe98dd95c5ccc0d99c80573565bcf9eb1541250153197`. The source of `Lit38.lean` follows.

```lean
import Lean
open Lean Elab Term
elab "exampleBytes" : term => pure (.lit (.byteArrayVal ⟨#[0, 255, 4]⟩))
theorem sameBytes : exampleBytes = exampleBytes := rfl
theorem sameString : "aaa" = "aaa" := rfl
```
