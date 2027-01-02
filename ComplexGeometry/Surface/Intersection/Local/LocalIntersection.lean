module

public import ComplexGeometry.Curve.Germ.VanishingOrder
public import ComplexGeometry.Divisor.Hypersurface.Cartier

/-!
# The local intersection order with a smooth divisor

Order is computed in an arbitrary regular local equation. It is
infinite at a point where the germ of the curve lies in the divisor.
-/

public noncomputable section

open Function Set Filter
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsSmoothHypersurface

open LineCocycle

variable {E M B : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [FiniteDimensional ℂ E] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set M} (D : IsSmoothHypersurface ℂ E S)
  {i : B → M} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)

/-- The section obtained by restricting a defining equation to the curve. -/
@[expose] def restrictionSection : ((D.line).pullback hi).sections :=
  (D.line).pullbackSections hi (D.canonicalSection)

theorem restrictionSection_zero_iff (b : B) :
    (D.restrictionSection hi).val b = 0 ↔ i b ∈ S :=
  D.canonicalSection_zero_iff (i b)

theorem restrictionSection_ne_zero_iff :
    D.restrictionSection hi ≠ 0 ↔ ¬ range i ⊆ S := by
  apply not_congr
  constructor
  · rintro h _ ⟨b,rfl⟩
    exact (D.restrictionSection_zero_iff hi b).mp
      (congrArg (fun s : ((D.line).pullback hi).sections ↦ s.val b) h)
  · intro h
    exact Subtype.ext (funext fun b ↦
      (D.restrictionSection_zero_iff hi b).mpr (h (mem_range_self b)))

variable [IsManifold 𝓘(ℂ) ∞ B]

/-- Order of contact, with value infinity for a contained germ. -/
@[expose] def intersectionOrder (b : B) : ℕ∞ :=
  ((D.line).pullback hi).vanishingOrder (D.restrictionSection hi) b

/-- The local intersection order is zero exactly when the point misses the divisor. -/
theorem intersectionOrder_eq_zero (b : B) :
    D.intersectionOrder hi b = 0 ↔ i b ∉ S := by
  rw [intersectionOrder,vanishingOrder_eq_zero,ne_eq,D.restrictionSection_zero_iff hi]

omit [IsManifold 𝓘(ℂ) ∞ B] in
/-- The local order is infinite exactly when the curve germ lies in the divisor. -/
theorem intersectionOrder_eq_top (b : B) :
    D.intersectionOrder hi b = ⊤ ↔ ∀ᶠ z in 𝓝 b, i z ∈ S := by
  rw [intersectionOrder,vanishingOrder_eq_top]
  exact eventually_congr (Eventually.of_forall (D.restrictionSection_zero_iff hi))

/-- Any regular local equation computes the local intersection order. -/
theorem intersectionOrder_eq {b : B} {f : M → ℂ} (hf : IsRegularEquationAt E S f (i b)) :
    D.intersectionOrder hi b = curveOrderAt (f ∘ i) b := by
  let L := D.line
  let s := D.canonicalSection
  let a := L.indexAt (i b)
  have hg := (D.isDefiningSection).equation (L.mem_domain (i b))
  obtain ⟨u,hu,hne,he⟩ := hg.associated hf
  have ht : (f ∘ i) =ᶠ[𝓝 b] (fun z ↦ (u ∘ i) z * (L.coeff s.val a ∘ i) z) :=
    hi.continuous.continuousAt.eventually he
  have huc := hu.comp b (hi b)
  have hz := (curveOrderAt_eq_zero huc).mpr hne
  rw [curveOrderAt_congr ht,curveOrderAt_mul huc (hg.regular.comp b (hi b)),hz,zero_add]
  rfl

variable [PreconnectedSpace B] (hn : ¬ range i ⊆ S)

include hn in
theorem intersectionOrder_ne_top (b : B) : D.intersectionOrder hi b ≠ ⊤ :=
  vanishingOrder_ne_top _ ((D.restrictionSection_ne_zero_iff hi).mpr hn) b

end ComplexGeometry.IsSmoothHypersurface
