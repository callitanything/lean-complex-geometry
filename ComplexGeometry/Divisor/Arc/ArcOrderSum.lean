module

public import ComplexGeometry.Divisor.DefiningSection.DefiningDivision
public import ComplexGeometry.Divisor.Arc.FiniteArc

/-!
# Orders on finitely many arcs as a measure for successive divisions
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι κ α : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections} {c : α → ℂ → X} [Fintype α]

theorem orderAlong_mapSections_ne_top (u : L.Hom K) (s : L.sections)
    {d : ℂ → X} (hd : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ d 0)
    (ht : K.orderAlong (u.mapSections s) d ≠ ⊤) :
    (L.homLine K).orderAlong u d ≠ ⊤ ∧ L.orderAlong s d ≠ ⊤ := by
  rw [orderAlong_mapSections u s hd] at ht
  exact ⟨fun h ↦ ht (by rw [h,top_add]),fun h ↦ ht (by rw [h,add_top])⟩

/-- Dividing a section of finite order on every arc by a factor that
vanishes at one of the centers strictly decreases the total order. -/
theorem sum_orderAlong_quotient_lt (u : L.Hom K) (s : L.sections)
    (hc : ∀ a, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ (c a) 0)
    (ht : ∀ a, K.orderAlong (u.mapSections s) (c a) ≠ ⊤)
    {b : α} (hb : s.val (c b 0) = 0) :
    ∑ a, ((L.homLine K).orderAlong u (c a)).toNat <
      ∑ a, (K.orderAlong (u.mapSections s) (c a)).toNat := by
  have he (a : α) := orderAlong_mapSections_ne_top u s (hc a) (ht a)
  have hadd (a : α) : (K.orderAlong (u.mapSections s) (c a)).toNat =
      ((L.homLine K).orderAlong u (c a)).toNat + (L.orderAlong s (c a)).toNat := by
    rw [orderAlong_mapSections u s (hc a), ENat.toNat_add (he a).1 (he a).2]
  apply Finset.sum_lt_sum
  · intro a _
    rw [hadd]
    exact Nat.le_add_right _ _
  refine ⟨b, Finset.mem_univ b, ?_⟩
  rw [hadd]
  exact Nat.lt_add_of_pos_right <| ENat.toNat_pos
    (fun h ↦ ((orderAlong_eq_zero (hc b)).mp h) hb) (he b).2

end LineCocycle

end ComplexGeometry
