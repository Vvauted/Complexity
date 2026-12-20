# R51 loop depth and function contracts

## Need and scope

An author with traversal work and a helper depth bound still needed to
reconstruct loop executions to show that repeated calls reuse capacity.
A guard can itself call a function and change the heap. A body can return
directly. Neither a count of iterations nor an unchanged handle justifies
a nesting bound.

This part of R51 covers fact reuse, calls and control flow in the
25/25/20/15/10/5 reference allocation. The coordinator owns structural
search and publication. Consumer proofs are separate.

## Proof and adaptation

* `DepthLoop` imports only `DepthBound`. The two obligations of
  `StmtDepthBound.while_uniform` are uniform guard depth followed by uniform
  body depth. The conclusion exposes their maximum directly.
  Generalizing the statement before induction lets the proof eliminate
  unrelated constructors by equality. At a false exit only the test needs
  rebuilding. A continuing round uses the actual post-guard state for the
  body and the post-body state for the induction hypothesis. A direct return
  retains the body's payload and final heap. Each fragment uses
  `RealizedExec.mono_depth` to fit the common capacity.
* `FunctionWorkDepth.of_stmt` needs a joint body proof and adds initialization
  work. `mono_bound` keeps its domain. Neither directly pairs a finished work
  proof with depth over all inputs. `UniformDepth` imports only `WorkDepth`
  and packages the original cost field with the depth proof specialized
  at the same arguments and heap using `trivial`. No work is added.
* Neither module adds private helpers, execution relations or tactic
  adapters. Authors still supply uniform fragment bounds, including the
  required callee evidence, and the actual function work theorem.
  Termination, realizability, range and memory safety, and physical space
  remain separate. The rule preserves the given word width and control.
  A depth proof restricted to particular inputs cannot stand in for the
  uniform premise.

## Failures and checks

All checks ran in isolated WSL scratch at `agents/r51-law` under
`$HOME/complexity-loop-night` with the public pinned `LEAN_PATH`,
`LEAN_NUM_THREADS=1` and `flock "$HOME/.complexity-loop-second.lock" lean -j2`.
The first check waited for the occupied slot. No shared build ran here.

The first two loop proofs supplied explicit guard and body arguments
to the induction hypothesis. Lean expected the statement equality in
the third position, then reported an overapplication when that equality
was moved there. Both statements are implicit. The checked invocation
is `ihRest tests iterations rfl`. The failed elaborations reported
`sorryAx` during error recovery and were discarded.

Both final modules passed individually. Scratch-only `#print axioms`
reported exactly `[propext, Classical.choice, Quot.sound]` for each of
`Ram.LanguageCompiler.StmtDepthBound.while_uniform` and
`Ram.LanguageCompiler.FunctionWorkDepth.of_uniform_depth`.

A scratch inference check initially used an existential witness.
The first attempt focused the natural-number goal, an underscore
required immediate synthesis, and swapping goals left a witness that
`apply` could not assign. The public driver's actual setup passed.
After `apply StmtDepthBound.mono`, applying the loop theorem inferred
both capacities from the two fragment proofs and left a reflexive
comparison. A guard proof alone failed to close the body goal as checked
by `fail_if_success`.

## Manual consumer

The complete `ComplexityDocs.Verification.FunctionDepth` chapter passed
against the public driver. The existing `Peaks.scan` now checks depth
one by reflexivity with only `leaf.property`. No helper, loop invariant
or program was added. Missing evidence, the restricted positive-input
domain and the certificate for `maxThree` each failed as required.
The four earlier negative checks for `maxThree` remain intact.
The text distinguishes automatic loop handling from the interactive
opt-in `ram_source_depth_step +loops`. The default interactive stop was
documented here and left to the driver owner for independent testing.
