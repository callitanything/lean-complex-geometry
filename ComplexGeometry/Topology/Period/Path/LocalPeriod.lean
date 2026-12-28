module

public import ComplexGeometry.Topology.Period.Character.PeriodEvaluation
public import Mathlib.Topology.LocallyConstant.Basic

/-!
# Computing periods from a local potential along a path
-/

public section

open Function Set Filter
open scoped Topology

namespace ComplexGeometry.IsCoverPeriod

variable {R : Type*} [AddCommGroup R]

variable {X T D : Type*} [TopologicalSpace X] [TopologicalSpace T] [TopologicalSpace D]
  {p : T → X} {hp : IsCoveringMap p} {u : T → R} {L : FirstHomology X →+ R}

/-- The auxiliary space need not cover the entire base. A lift of the one
path and agreement of the two potentials up to local constants suffice. -/
theorem evaluate_local (h : IsCoverPeriod hp u L) (hs : Surjective p)
    {q : D → X} {v : D → R}
    (hd : ∀ t z, p t = q z → ∃ r : R,
      ∀ᶠ ab : T × D in 𝓝 (t, z), p ab.1 = q ab.2 → u ab.1 = r + v ab.2)
    {x : X} (γ : Path x x) (Γ : C(unitInterval, D)) (he : q ∘ Γ = γ) :
    L (hurewicz x (.of (.mk γ))).toAdd = v (Γ 1) - v (Γ 0) := by
  obtain ⟨t, ht⟩ := hs x
  obtain ⟨Λ, hΛ, _⟩ := hp.exists_path_lifts γ.toContinuousMap t (γ.source.trans ht.symm)
  have hpq (s : unitInterval) : p (Λ s) = q (Γ s) :=
    (congrFun hΛ s).trans (congrFun he s).symm
  let F : unitInterval → R := fun s => u (Λ s) - v (Γ s)
  have hF : IsLocallyConstant F := by
    apply (IsLocallyConstant.iff_eventually_eq F).mpr
    intro s
    obtain ⟨r, hr⟩ := hd (Λ s) (Γ s) (hpq s)
    have hr0 : u (Λ s) = r + v (Γ s) := (mem_of_mem_nhds hr) (hpq s)
    have hnear : ∀ᶠ t in 𝓝 s, p (Λ t) = q (Γ t) → u (Λ t) = r + v (Γ t) :=
      ((Λ.continuous.prodMk Γ.continuous).continuousAt.tendsto.eventually hr)
    filter_upwards [hnear] with t ht
    dsimp [F]
    have hh := ht (hpq t)
    rw [hh,hr0,add_sub_cancel_right,add_sub_cancel_right]
  have heq : F 1 = F 0 := hF.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ _) (mem_univ _)
  have hv := h.evaluate γ Λ hΛ
  dsimp [F] at heq
  rw [hv,sub_eq_iff_eq_add.mp heq]
  abel

end ComplexGeometry.IsCoverPeriod
