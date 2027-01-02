module

import ComplexGeometry.Divisor.Equation.LocalDivisibility
public import ComplexGeometry.Curve.Germ.CurveOrder
public import ComplexGeometry.LineBundle.Morphism.Divisibility
public import ComplexGeometry.LineBundle.Section.Ratio

/-!
# Order of a section along a holomorphic arc

The arc is only required to be holomorphic at zero. Its values outside
the chosen chart play no role.
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {A : LineCocycle E M κ}
  {s : L.sections} {u : A.sections} {c : ℂ → M}

def orderAlong (L : LineCocycle E M ι) (s : L.sections) (c : ℂ → M) : ℕ∞ :=
  curveOrderAt (L.coeff s.val (L.indexAt (c 0)) ∘ c) 0

theorem orderAlong_eq_zero (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0) :
    L.orderAlong s c = 0 ↔ s.val (c 0) ≠ 0 := by
  have hh := ((L.mem_sections_iff_at_index.mp s.property) (c 0)).comp 0 hc
  rw [orderAlong, curveOrderAt_eq_zero hh]
  simp

theorem DividesSection.le_orderAlong (h : DividesSection s u)
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0) :
    L.orderAlong s c ≤ A.orderAlong u c := by
  obtain ⟨g, hg, he⟩ := h.local_factor (c 0)
  have hg' := (hg.self_of_nhds).comp 0 hc
  have hs := ((L.mem_sections_iff_at_index.mp s.property) (c 0)).comp 0 hc
  have he' := hc.continuousAt.eventually he
  have hh : (A.coeff u.val (A.indexAt (c 0)) ∘ c) =ᶠ[𝓝 (0 : ℂ)]
      (fun z ↦ (g ∘ c) z * (L.coeff s.val (L.indexAt (c 0)) ∘ c) z) := he'
  change curveOrderAt _ 0 ≤ curveOrderAt _ 0
  rw [curveOrderAt_congr hh, curveOrderAt_mul hg' hs]
  exact le_add_self

theorem Iso.orderAlong_eq (e : L.Iso A) (s : L.sections)
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0) :
    A.orderAlong (e.sectionsEquiv s) c = L.orderAlong s c := by
  apply le_antisymm
  · have hh : DividesSection (e.sectionsEquiv s) s := ⟨e.symm.hom, by
      change e.sectionsEquiv.symm (e.sectionsEquiv s) = s
      exact e.sectionsEquiv.symm_apply_apply s⟩
    exact hh.le_orderAlong hc
  · have hh : DividesSection s (e.sectionsEquiv s) := ⟨e.hom, rfl⟩
    exact hh.le_orderAlong hc

theorem orderAlong_powSection (s : L.sections) (k : ℕ)
    (hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, E) ∞ c 0) :
    (L.power k).orderAlong (L.powSection s k) c = (k : ℕ∞) * L.orderAlong s c := by
  have hs := ((L.mem_sections_iff_at_index.mp s.property) (c 0)).comp 0 hc
  have he : ((L.power k).coeff (L.powSection s k).val ((L.power k).indexAt (c 0)) ∘ c) =
      (fun z ↦ (L.coeff s.val (L.indexAt (c 0)) (c z)) ^ k) := by
    funext z
    simp [coeff, power, powSection_apply, zpow_natCast, mul_pow]
  change curveOrderAt _ 0 = _
  rw [he]
  change curveOrderAt (fun z ↦ (L.coeff s.val (L.indexAt (c 0)) ∘ c) z ^ k) 0 = _
  exact curveOrderAt_pow hs k

end ComplexGeometry.LineCocycle
