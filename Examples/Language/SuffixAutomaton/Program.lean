/-
Copyright (c) 2026 vvauted. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: vvauted
-/
import Complexity.Language.Syntax

/-! # Online binary suffix automaton extension

A row holds length, link, zero edge and one edge. State zero is null.
The first round initializes the new last state. A nonzero target marks
the redirect phase. Both walks follow suffix links in the shared table.
-/

namespace Complexity.Language.Examples.SuffixAutomaton

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000
source_program SAM where
  def extend (a : Buffer Nat) (last : Nat) (fresh : Nat) (bit : Nat) : Nat := do
    let mut p := fresh
    let mut target := 0
    while 0 < fresh do
      if p == fresh then
        let n ← a.get (4 * last)
        a.set (4 * fresh) (n + 1)
        p := last
      else
        if target == 0 then
          if p == 0 then
            a.set (4 * fresh + 1) 1
            return fresh + 1
          else
            let q ← a.get (4 * p + 2 + bit)
            if q == 0 then
              let up ← a.get (4 * p + 1)
              a.set (4 * p + 2 + bit) fresh
              p := up
            else
              let n ← a.get (4 * p)
              let m ← a.get (4 * q)
              if n + 1 == m then
                a.set (4 * fresh + 1) q
                return fresh + 1
              else
                let c := fresh + 1
                let link ← a.get (4 * q + 1)
                let zero ← a.get (4 * q + 2)
                let one ← a.get (4 * q + 3)
                a.set (4 * c) (n + 1)
                a.set (4 * c + 1) link
                a.set (4 * c + 2) zero
                a.set (4 * c + 3) one
                a.set (4 * q + 1) c
                a.set (4 * fresh + 1) c
                target := q
        else
          if p == 0 then
            return fresh + 2
          else
            let dest ← a.get (4 * p + 2 + bit)
            if dest == target then
              let up ← a.get (4 * p + 1)
              a.set (4 * p + 2 + bit) (fresh + 1)
              p := up
            else
              return fresh + 2
    return fresh

end Complexity.Language.Examples.SuffixAutomaton
