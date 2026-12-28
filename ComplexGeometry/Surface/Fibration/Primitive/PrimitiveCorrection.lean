module

public import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFibreProduct

/-!
# The fibrewise factorization needed to compare a differential with evaluation
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B] [T2Space B]
  {p : X → B} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ) ∞ p)
  [CompactSpace X] [PreconnectedSpace X] [Nontrivial B] (hs : Surjective p)

variable {κ : Type*} {A : LineCocycle E X κ}

/-- Along every fibre the section has precisely the primitive equation
to the geometric multiplicity minus one, up to a unit. -/
def IsPrimitiveCorrection (u : A.sections) : Prop :=
  ∀ b : B, ∃ f : ((primitiveFibreLine hp hs b).power
      (↑(fibreMultiplicity hp hs b - 1 : ℕ))).Hom A,
    f.mapSections ((primitiveFibreLine hp hs b).powSection (primitiveFibreSection hp hs b)
      (fibreMultiplicity hp hs b - 1)) = u ∧ ∀ x, p x = b → f.val x ≠ 0

variable {hp hs} {u : A.sections} (h : IsPrimitiveCorrection hp hs u)

include h

theorem IsPrimitiveCorrection.ne_zero_of_regular (e : E ≃ₗ[ℂ] ℂ × ℂ) {y : X}
    (hd : ∀ x, p x = p y → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) : u.val y ≠ 0 := by
  apply nonzero_off_multipleFibreValues hp hs h y
  change ¬ 1 < fibreMultiplicity hp hs (p y)
  rw [fibreMultiplicity_regular hp hs e _ hd]
  exact lt_irrefl _

theorem IsPrimitiveCorrection.map {ι : Type*} {K : LineCocycle E X ι} (φ : A.Iso K) :
    IsPrimitiveCorrection hp hs (φ.sectionsEquiv u) := by
  intro b
  obtain ⟨f,he,hf⟩ := h b
  refine ⟨φ.hom.comp f,?_,fun x hx ↦ mul_ne_zero (φ.ne_zero x) (hf x hx)⟩
  rw [← he]
  apply Subtype.ext
  funext x
  rw [Hom.mapSections_apply,Hom.comp_apply,Iso.sectionsEquiv_apply,
    Hom.mapSections_apply,mul_assoc]

end ComplexGeometry
