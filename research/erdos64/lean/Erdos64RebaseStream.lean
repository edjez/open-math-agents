import Erdos64ProgramCuts
import Erdos64RebaseWitness

/-! Check a stream that can cite an earlier Hamiltonian-path case at any node. -/
namespace Erdos64SmallEnumeration.RebaseStream

open SimpleGraph
variable {n : ℕ} {α : Type}

def replay (config : ProgramCuts.Config n α) (cut : ℕ → ℕ → Bool) :
    ℕ → ℕ → ProgramTrace α → Option (ProgramTrace α)
  | 0, _, _ => none
  | fuel+1, mask, trace => do
    let (tag, payload, nodes) ← config.read trace.nodes
    if tag == 0 then
      if cut mask payload then some {trace with nodes := nodes} else none
    else
      runCertifiedProgramStep n config.pruner (fun _ => some (tag-1, payload, nodes))
        config.endpoint (replay config cut fuel) mask trace

theorem replay_sound (config : ProgramCuts.Config n α) (cut : ℕ → ℕ → Bool)
    (cutSound : ∀ mask payload, cut mask payload = true → ProgramCuts.Block n mask)
    (fuel : ℕ) {mask : ℕ} {trace rest : ProgramTrace α}
    (yes : replay config cut fuel mask trace = some rest) : ProgramCuts.Block n mask := by
  induction fuel generalizing mask trace rest with
  | zero => simp [replay] at yes
  | succ fuel ih =>
    cases read : config.read trace.nodes with
    | none => simp [replay,read] at yes
    | some info =>
      obtain ⟨tag,payload,nodes⟩ := info
      simp only [replay,read] at yes
      change (if tag == 0 then
          if cut mask payload then some {trace with nodes := nodes} else none
        else runCertifiedProgramStep n config.pruner (fun _ => some (tag-1,payload,nodes))
          config.endpoint (replay config cut fuel) mask trace) = some rest at yes
      split at yes
      · split at yes
        next good => exact cutSound _ _ good
        next => cases yes
      · intro Q _ base sym sub degrees
        exact runCertifiedProgramStep_sound config.pruner _ config.endpoint _ yes
          Q base sym sub degrees (fun checked b s g => ih checked Q b s g degrees)

def checkWith (config : ProgramCuts.Config n α) (fuel mask : ℕ) (cut : ℕ → ℕ → Bool)
    (trace : ProgramTrace α) : Bool :=
  match replay config cut fuel mask trace with
  | some ⟨nodes, []⟩ => config.empty nodes
  | _ => false

theorem checkedWith (config : ProgramCuts.Config n α) (fuel mask : ℕ) (cut : ℕ → ℕ → Bool)
    (trace : ProgramTrace α)
    (sound : ∀ m p, cut m p = true → ProgramCuts.Block n m)
    (ok : checkWith config fuel mask cut trace = true) : ProgramCuts.Block n mask := by
  unfold checkWith at ok
  split at ok
  next h => exact replay_sound config cut sound fuel h
  next => cases ok

def check (config : ProgramCuts.Config n α) (fuel mask : ℕ) (allowed : ℕ → ℕ → Bool)
    (trace : ProgramTrace α) : Bool :=
  checkWith config fuel mask (fun m p => validCut n m p allowed) trace

theorem checked (config : ProgramCuts.Config n α) (fuel mask : ℕ) (allowed : ℕ → ℕ → Bool)
    (trace : ProgramTrace α)
    (previous : ∀ i j, allowed i j = true → ProgramCuts.Block n (seed n i j))
    (ok : check config fuel mask allowed trace = true) : ProgramCuts.Block n mask :=
  checkedWith config fuel mask _ trace (fun _ _ h => validCut_sound previous h) ok

end Erdos64SmallEnumeration.RebaseStream
