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

* [Round 1. Counted loops and variable inner work](R01.md)
