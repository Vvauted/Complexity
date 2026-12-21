# Proof workflow iterations

Each iteration starts with an assessment of the whole proof workflow, from
writing a source program through stating mathematical goals and checking its
compiled resource bounds. Choose the next problem from observed friction
in the library and independent programs. Write a design brief before
implementation, assign disjoint work, then record the changes, unsuccessful
attempts, validation and remaining work. Reassess priorities after each round.

No evaluation problems, private traces, published answers or scores inform
the API, development examples or checks. The examples exercise public
contracts. An invariant, a bound comparison, and any assumptions about
memory or word size must be justified in Lean. The frontend and the machine
certificate continue to refer to the same program.

## Division of work

The coordinator identifies gaps, designs general APIs and automation,
implements tactic and tooling changes, reviews the results and integrates
the build. Assign all Lean proof work to subagents, including library
lemmas, examples, manual proofs, regression checks and axiom probes.
Return failed proof obligations to their owners. Record failures that
identify a missing general capability before considering a client workaround.

## Generalization checks

Choose rules from the public semantics. Keep algorithm names, concrete
layouts, model behavior and demonstration-specific constants out of
dispatch. A client can motivate a question, but cannot justify a new
proof rule by itself. Preserve the original claims, assumptions and
failure checks when comparing proof effort. Count private adapters as
author work.

Distinguish open replays from independent trials. Record what the
implementer had already seen and the first result on a frozen version,
including timeouts, residual goals and missing evidence. If a diagnostic
or generic change warrants a revision, report the revision separately.
A repeated success on the same client is a regression check. Assess
transfer with another structure chosen independently. Avoid extrapolating
a success rate or a performance gain from selected examples.

## Engineering priorities

These proportions guide which bottlenecks to address. They are planning
weights, not measurements of time spent or of coverage.

| Priority | Work | Weight |
| --- | --- | ---: |
| P0 | In-place array updates, the heap and frames | 25% |
| P0 | Reuse of facts across correctness and resource proofs | 25% |
| P0 | Calls, contract composition and verified cost propagation | 20% |
| P1 | Control flow, invariants, early returns and recursion | 15% |
| P1 | Asymptotics, word width and physical space | 10% |
| P1 | Diagnostics and discovery | 5% |

After the initial scalar and parsing work, prioritize the first three areas
together. A candidate design should distinguish a fact proved once and
reused from a fact hidden behind a program-specific adapter. Record both
the remaining mathematical obligations and any manual state transport.
Supplement positive consumers with cases that must fail without the
relevant range, alias or progress hypotheses.

Use different structures as probes. Candidates include a two-ended scan
for a decreasing potential, divide and conquer for subcall contracts and
recurrences, temporary storage for peak usage, and a sequence of mutations
for representation invariants and amortized costs. Revisit the choice after
each round. Avoid expanding the example inventory without a reusable gain.

## Findings from checked applications

* [Two amortized algorithms and the original proof workload](R25-FINDINGS.md)
* [Read transport, ranges and continuations](R26-R30-FINDINGS.md)
* [Calls, capacity and selected evidence](R31-R36-FINDINGS.md)
* [Shared recursive proofs and reliable range checks](R37-R40-FINDINGS.md)
* [Choosing contracts, proof evidence and budgets in a compiled program](R41-R56-FINDINGS.md)

## Iterations

* [Round 1. Counted loops and variable inner work](R01.md)
* [Round 2. From raw computations to parsed guarantees](R02.md)
* [Round 3. Reuse the effect and cost of a mutating call](R03.md)
* [Round 4. Lift a source execution using checked ranges and nesting](R04.md)
* [Round 5. Scoped storage and completion on a successful execution](R05.md)
* [Round 6. Shared progress for a data-dependent scan](R06.md)
* [Round 7. Sequential recursive calls on borrowed input](R07.md)
* [Round 8. Consecutive mutating calls](R08.md)
* [Round 9. Reuse the current cell across a call and a write](R09.md)
* [Round 10. From recursive execution to a parsed resource bound](R10.md)
* [Round 11. Carry existing evidence through source proofs and publication](R11.md)
* [Round 12. From checked function budgets to public resource bounds](R12.md)
* [Round 13. Reuse a priced imported mutator and observe its final heap](R13.md)
* [Round 14. Chain calls on updated and disjoint views](R14.md)
* [Round 15. Carry source totality through branches, reads, writes and scratch](R15.md)
* [Round 16. Total continuations, inferred call bounds and reusable storage](R16.md)
* [Round 17. Publish a represented result with its inferred invocation price](R17.md)
* [Round 18. Exchange cells across overlapping views with imported writes](R18.md)
* [Round 19. Link a budget and publish its arena execution](R19.md)
* [Round 20. Check a call-closed part of a mixed program](R20.md)
* [Round 21. Derive static literal widths and non-expanding arithmetic bounds](R21.md)
* [Round 22. Apply generated call equations at computed arguments](R22.md)
* [Round 23. Carry buffer observations through reads, calls and writes](R23.md)
* [Round 24. Recover an overlapping reader across several writes](R24.md)
* [Round 25. Amortized range updates and online suffix automaton construction](R25.md)
* [Round 26. Recover point reads from actual writes and frames](R26.md)
* [Round 27. Check word ranges along fixed-cursor execution paths](R27.md)
* [Round 28. Reuse checked payloads through potentially aliasing writes](R28.md)
* [Round 29. Measure path proof work and share coordinate rules](R29.md)
* [Round 30. Reuse callee observations and preserve measured call boundaries](R30.md)
* [Round 31. Reduce lexical bindings before carrying them forward](R31.md)
* [Round 32. Carry frames between measured calls](R32.md)
* [Round 33. Compose actual arena calls with amortized time and cumulative space](R33.md)
* [Round 34. Reuse typed observations for launch premises](R34.md)
* [Round 35. Admit a schedule from pointwise evidence and aggregate headroom](R35.md)
* [Round 36. Share explicitly selected proof fields with a tactic](R36.md)
* [Round 37. Retain measured branch observations at effects](R37.md)
* [Round 38. Reuse recursive proofs of work and internal call depth](R38.md)
* [Round 39. Use existing invariants when checking path ranges](R39.md)
* [Round 40. Retain checked arithmetic declarations in read-bound proofs](R40.md)
* [Round 41. Splay from an ordinary BST to a linked RAM history](R41.md)
* [Round 42. Retain the depth witness for physical address bounds](R42.md)
* [Round 43. Derive function argument ranges from represented memory](R43.md)
* [Round 44. Compose physical frames and diagnose missing premises](R44.md)
* [Round 45. Carry representations and physical frames across mutations](R45.md)
* [Round 46. Discharge compiler arithmetic on paired call paths](R46.md)
* [Round 47. Reuse a checked case split in separate inductions](R47.md)
* [Round 48. Prove guards from reads at equal coordinates](R48.md)
* [Round 49. Establish call inputs at the actual intermediate heap](R49.md)
* [Round 50. Reuse a strict comparison when the opposite guard runs first](R50.md)
* [Round 51. Infer the uniform depth of loop guards and bodies](R51.md)
* [Round 52. Propagate joint bounds through calls with postconditions](R52.md)
* [Round 53. Share one compiled history across work and address bounds](R53.md)
* [Round 54. Reuse read evidence, access witnesses and word ranges](R54.md)
* [Round 55. Infer both call-chain prices on a specified input domain](R55.md)
* [Round 56. Scale verified progress by a common symbolic cost](R56.md)
* [Round 57. Replay a source equation from observed effects](R57.md)
* [Round 58. Check successful paths from table observations](R58.md)
* [Round 59. Compose measured calls across branch-dependent updates](R59.md)
* [Round 60. Project facts through known representations](R60.md)
* [Round 61. Measure reads from checked observations](R61.md)
* [Round 62. Measure reads and writes through actual intermediate heaps](R62.md)
* [Round 63. Share one mathematical observation across measured and source calls](R63.md)
* [Round 64. Select local work and depth contracts at the reached call](R64.md)
* [Round 65. Project uniform helper budgets to paired caller bounds](R65.md)
* [Round 66. Align represented scalars with selected mathematical bounds](R66.md)
* [Round 67. State the selected subproblem directly in structural induction](R67.md)
* [Round 68. Read through successful stores on the reached heap](R68.md)
* [Round 69. Expose a named fixed cost before induction](R69.md)
* [Round 70. Give a paired helper budget checked names](R70.md)
* [Round 71. Share the mathematical search step across independent proofs](R71.md)
* [Round 72. Decide known guards from the test and its actual read observations](R72.md)
* [Round 73. Follow an observed path in source total correctness](R73.md)
* [Round 74. Instantiate observations at the reached read address](R74.md)
* [Round 75. Carry helper contracts across local work and branch decisions](R75.md)
* [Round 76. Use total contracts and returned frames on source paths](R76.md)
* [Round 77. Construct writes through current views and reached source effects](R77.md)
* [Round 78. Match certified helper prices inside recursive work and depth comparisons](R78.md)
* [Round 79. Launch from conditional paired bounds at the original stack allowance](R79.md)
* [R57–R79 findings in Chinese. 从一次读写到整段调用的证明复用](R57-R79-FINDINGS.md)
* [Round 80. Derive intermediate reads and writes from the current call postcondition](R80.md)
* [Round 81. Select reusable helper contracts by the reached arguments and heap](R81.md)
* [Round 82. Use selected nested evidence at the actual source and resource entry](R82.md)
* [Round 83. Transfer address bounds to the recorded invocation at its exact duration](R83.md)
* [Round 84. Make the standalone author import cover paths and conditional budgets](R84.md)
* [Round 85. Recover conditional work and depth from the same measured source execution](R85.md)
* [Round 86. Infer paired bounds from measured executions at a justified width](R86.md)
* [Round 87. Select source contracts and proved calls at the reached input](R87.md)
* [Round 88. Recover helper parameters from the reached input and current observations](R88.md)
* [Round 89. Compose represented tree changes and replay observations at their actual heaps](R89.md)
* [Round 90. Follow conditional cell updates across aliased helper calls](R90.md)
* [Round 91. Normalize work and depth before leaving a helper continuation](R91.md)
* [Round 92. Accept algebraic function bounds with checked initialization](R92.md)
* [Round 93. Combine frame proofs and conditional cell updates on one heap history](R93.md)
* [R80–R93 findings in Chinese. 调用结束以后，哪些事实可以直接用](R80-R93-FINDINGS.md)
* [Round 94. Propagate proved upper bounds across dependent calls](R94.md)
* [Round 95. Launch a measured return at its actual machine entry](R95.md)
* [Round 96. Transfer measured step bounds to amortized charges](R96.md)
* [Round 97. Infer measured path costs from observed branch decisions](R97.md)
* [Round 98. Compose measured calls from their reached inputs and witnesses](R98.md)
* [Round 99. Reuse proved transitions at each recursive edge](R99.md)
* [Round 100. Reuse one successful source execution in measured calls](R100.md)
* [Round 101. Infer the local charge of a recursive source body](R101.md)
* [Round 102. Find recursive measurements at reached child entries](R102.md)
* [Round 103. Transfer a local potential lemma to measured operations and prefixes](R103.md)
* [Round 104. Publish measured and paired proofs at the supplied machine launch](R104.md)
* [Round 105. Record the deferred registered-input design](R105.md)
* [Round 106. Generate an induction theorem for each successful source action](R106.md)
* [Round 107. Use the theorem on bisection, range updates and splaying](R107.md)
* [Round 108. Recover allocations, views, loop calls and safe scope exits](R108.md)
* [Round 109. Exercise ordinary public imports and document proof reuse](R109.md)
* [Round 110. Recover the outside-row guarantee in the existing range bridge](R110.md)
* [R94–R110 中文复盘。已经写过程序，为什么还要再描述一次递归](R94-R110-FINDINGS.md)
* [Round 111. Carry an invariant to the last reached guard](R111.md)
* [Round 112. Share source evidence and observations along one checked descent](R112.md)
* [Round 113. Launch one joint source and resource certificate](R113.md)
* [R112–R113 中文复盘。一次执行，哪些事实能被后面的证明直接使用](R112-R113-FINDINGS.md)
* [Round 114. Compare independent proof authors on fixed library snapshots](R114.md)
* [R114 独立算法验证中出现了哪些重复证明](R114-FINDINGS.md)
* [Round 115. Reduce repeated call and array proofs](R115.md)
* [R115 完整证明改写对照与保留的义务](R115-FINDINGS.md)
