module

import ComplexGeometry.Surface.Elliptic.Multiple.MultipleFiberProduct
public import ComplexGeometry.Surface.Elliptic.Period.FiberMultiplicity

/-!
# The fiberwise factorization needed to compare a differential with evaluation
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

/-- Along every fiber the section has precisely the primitive equation
to the geometric multiplicity minus one, up to a unit. -/
def IsPrimitiveCorrection (u : A.sections) : Prop :=
  ∀ b : B, ∃ f : ((primitiveFiberLine hp hs b).power
      (↑(fiberMultiplicity hp hs b - 1 : ℕ))).Hom A,
    f.mapSections ((primitiveFiberLine hp hs b).powSection (primitiveFiberSection hp hs b)
      (fiberMultiplicity hp hs b - 1)) = u ∧ ∀ x, p x = b → f.val x ≠ 0

variable {hp hs} {u : A.sections} (h : IsPrimitiveCorrection hp hs u)

include h

theorem IsPrimitiveCorrection.ne_zero_of_regular {y : X}
    (hd : ∀ x, p x = p y → Surjective (mfderiv 𝓘(ℂ,E) 𝓘(ℂ) p x)) : u.val y ≠ 0 := by
  apply nonzero_off_multipleFiberValues hp hs h y
  change ¬ 1 < fiberMultiplicity hp hs (p y)
  rw [fiberMultiplicity_regular hp hs _ hd]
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
