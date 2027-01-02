module

public import ComplexGeometry.LineBundle.Section.Differential.Multiplicity
import ComplexGeometry.Divisor.DefiningSection.DefiningDivision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Orders of products on discs and powers at points
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

namespace LineCocycle

variable {E X ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {s : L.sections} {t : K.sections}

theorem orderAlong_tensorSections (s : L.sections) (t : K.sections) {c : ℂ → X}
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ,E) ∞ c 0) :
    (L.tensor K).orderAlong (L.tensorSections K s t) c = L.orderAlong s c + K.orderAlong t c := by
  have hu := (L.mem_sections_iff_at_index.mp s.property (c 0)).comp 0 hc
  have hv := (K.mem_sections_iff_at_index.mp t.property (c 0)).comp 0 hc
  have he : (L.tensor K).coeff (L.tensorSections K s t).val ((L.tensor K).indexAt (c 0)) ∘ c =
      fun z ↦ (L.coeff s.val (L.indexAt (c 0)) ∘ c) z *
        (K.coeff t.val (K.indexAt (c 0)) ∘ c) z := by
    funext z
    exact L.tensor_coeff_mul K s.val t.val _ _ _
  unfold orderAlong
  rw [he,curveOrderAt_mul hu hv]

theorem multiplicityAt_powSection (s : L.sections) (n : ℕ) (a : X) :
    (L.power n).multiplicityAt (L.powSection s n) a = n * L.multiplicityAt s a := by
  apply le_antisymm
  · obtain ⟨c,rfl,hc,he⟩ := exists_orderAlong_eq_multiplicityAt s a
    rw [← he,← orderAlong_powSection s n hc]
    exact multiplicityAt_le_orderAlong _ hc
  · obtain ⟨c,rfl,hc,he⟩ := exists_orderAlong_eq_multiplicityAt (L.powSection s n) a
    rw [← he,orderAlong_powSection s n hc]
    exact mul_le_mul_right (multiplicityAt_le_orderAlong _ hc) _

theorem multiplicityAt_mapSections_ge (u : L.Hom K) (s : L.sections) (a : X) :
    (L.homLine K).multiplicityAt u a + L.multiplicityAt s a ≤ K.multiplicityAt (u.mapSections s) a := by
  obtain ⟨c,rfl,hc,he⟩ := exists_orderAlong_eq_multiplicityAt (u.mapSections s) a
  rw [← he,orderAlong_mapSections u s hc]
  exact add_le_add (multiplicityAt_le_orderAlong _ hc) (multiplicityAt_le_orderAlong _ hc)

end LineCocycle

end ComplexGeometry
