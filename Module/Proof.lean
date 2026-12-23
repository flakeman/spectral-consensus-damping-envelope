import Lean

namespace SpectralDamping

structure ControllerState where
  residual : Nat
  energy : Nat

structure DampingStep where
  step : ControllerState → ControllerState
  contract : ∀ s, (step s).residual ≤ s.residual
  dissipate : ∀ s, (step s).energy ≤ s.energy

def rollout (D : DampingStep) : Nat → ControllerState → ControllerState
  | 0, s => s
  | n + 1, s => D.step (rollout D n s)

theorem rollout_residual_bound (D : DampingStep) (n : Nat) (s : ControllerState) :
    (rollout D n s).residual ≤ s.residual := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (D.contract (rollout D k s)) ih

theorem rollout_energy_bound (D : DampingStep) (n : Nat) (s : ControllerState) :
    (rollout D n s).energy ≤ s.energy := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans (D.dissipate (rollout D k s)) ih

end SpectralDamping
