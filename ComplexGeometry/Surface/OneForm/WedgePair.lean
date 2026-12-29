module

public import ComplexGeometry.Surface.OneForm.Wedge
public import ComplexGeometry.Manifold.OneForm.Holomorphic.Identity
public import ComplexGeometry.Manifold.Canonical.Section.PowerHartogs

/-!
# Separating holomorphic forms by a pair with nonzero wedge
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.holomorphicOneForms

open Module

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [ConnectedSpace X]
  (e : Basis (Fin 2) ℂ E) {α β : holomorphicOneForms E X}

theorem injective_wedge_pair (h : wedge e α β ≠ 0) :
    Injective ((wedge e α).prod (wedge e β)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro γ hγ
  have ha := (wedge_eq_zero_iff e α γ).mp (congrArg Prod.fst hγ)
  have hb := (wedge_eq_zero_iff e β γ).mp (congrArg Prod.snd hγ)
  by_contra hn
  apply h
  apply canonicalPower_ext_of_dense (dense_nonzero hn)
  intro x hx
  obtain ⟨u, hu⟩ : ∃ u, γ.val x u ≠ 0 := by
    by_contra! hz
    exact hx (ContinuousLinearMap.ext fun v ↦ hz v)
  rw [wedge_apply]
  change _ = 0
  apply mul_left_cancel₀ hu
  linear_combination β.val x (e 1) * ha x (e 0) u - β.val x (e 0) * ha x (e 1) u +
    α.val x u * hb x (e 1) (e 0)

end ComplexGeometry.holomorphicOneForms
