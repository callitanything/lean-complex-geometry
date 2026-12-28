module

public import ComplexGeometry.Surface.Intersection.Curve.CurveIntersection

/-!
# The local intersection order with a smooth divisor

Order is computed in an arbitrary regular local equation. It is
infinite at a point where the germ of the curve lies in the divisor.
-/

@[expose] public noncomputable section

open Function Set Filter
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.IsSmoothHypersurface

open LineCocycle

variable {E M : Type*} {B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
  [FiniteDimensional ℂ E] [TopologicalSpace B] [ChartedSpace ℂ B]
  {S : Set M} (D : IsSmoothHypersurface ℂ E S) (e : E ≃ₗ[ℂ] ℂ × ℂ)
  {i : B → M} (hi : ContMDiff 𝓘(ℂ) 𝓘(ℂ,E) ∞ i)

/-- The section obtained by restricting a defining equation to the curve. -/
def restrictionSection : ((D.line e).pullback hi).sections :=
  (D.line e).pullbackSections hi (D.canonicalSection e)

theorem restrictionSection_zero_iff (b : B) :
    (D.restrictionSection e hi).val b = 0 ↔ i b ∈ S :=
  D.canonicalSection_zero_iff e (i b)

theorem restrictionSection_ne_zero_iff :
    D.restrictionSection e hi ≠ 0 ↔ ¬ range i ⊆ S := by
  apply not_congr
  constructor
  · rintro h _ ⟨b,rfl⟩
    exact (D.restrictionSection_zero_iff e hi b).mp
      (congrArg (fun s : ((D.line e).pullback hi).sections ↦ s.val b) h)
  · intro h
    exact Subtype.ext (funext fun b ↦
      (D.restrictionSection_zero_iff e hi b).mpr (h (mem_range_self b)))

variable [IsManifold 𝓘(ℂ) ∞ B]

/-- Order of contact, with value infinity for a contained germ. -/
def intersectionOrder (b : B) : ℕ∞ :=
  ((D.line e).pullback hi).vanishingOrder (D.restrictionSection e hi) b

theorem intersectionOrder_eq_zero (b : B) :
    D.intersectionOrder e hi b = 0 ↔ i b ∉ S := by
  rw [intersectionOrder,vanishingOrder_eq_zero,ne_eq,D.restrictionSection_zero_iff e hi]

omit [IsManifold 𝓘(ℂ) ∞ B] in
theorem intersectionOrder_eq_top (b : B) :
    D.intersectionOrder e hi b = ⊤ ↔ ∀ᶠ z in 𝓝 b, i z ∈ S := by
  rw [intersectionOrder,vanishingOrder_eq_top]
  exact eventually_congr (Eventually.of_forall (D.restrictionSection_zero_iff e hi))

theorem intersectionOrder_eq {b : B} {f : M → ℂ} (hf : IsRegularEquationAt E S f (i b)) :
    D.intersectionOrder e hi b = curveOrderAt (f ∘ i) b := by
  let L := D.line e
  let s := D.canonicalSection e
  let a := L.indexAt (i b)
  have hg := (D.isDefiningSection e).equation (L.mem_domain (i b))
  obtain ⟨u,hu,hne,he⟩ := hg.associated e hf
  have ht : (f ∘ i) =ᶠ[𝓝 b] (fun z ↦ (u ∘ i) z * (L.coeff s.val a ∘ i) z) :=
    hi.continuous.continuousAt.eventually he
  have huc := hu.comp b (hi b)
  have hz := (curveOrderAt_eq_zero huc).mpr hne
  rw [curveOrderAt_congr ht,curveOrderAt_mul huc (hg.regular.comp b (hi b)),hz,zero_add]
  rfl

theorem intersectionOrder_eq_of_equiv (e' : E ≃ₗ[ℂ] ℂ × ℂ) (b : B) :
    D.intersectionOrder e hi b = D.intersectionOrder e' hi b := by
  have hf := (D.isDefiningSection e).equation ((D.line e).mem_domain (i b))
  exact (D.intersectionOrder_eq e hi hf).trans (D.intersectionOrder_eq e' hi hf).symm

variable [PreconnectedSpace B] (hn : ¬ range i ⊆ S)

include hn in
theorem intersectionOrder_ne_top (b : B) : D.intersectionOrder e hi b ≠ ⊤ :=
  vanishingOrder_ne_top _ ((D.restrictionSection_ne_zero_iff e hi).mpr hn) b

end ComplexGeometry.IsSmoothHypersurface
