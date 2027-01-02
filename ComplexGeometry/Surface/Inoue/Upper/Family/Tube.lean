module

public import ComplexGeometry.Manifold.Open.NestedOpen
public import ComplexGeometry.Surface.Inoue.Upper.Family.FamilyCover
public import ComplexGeometry.Surface.Inoue.Upper.Family.Patch
public import ComplexGeometry.Topology.FiberBundle.LocalProduct.FiberTube
import ComplexGeometry.Surface.Inoue.Upper.Family.FamilyOpen
import ComplexGeometry.Surface.Inoue.Upper.Family.PatchRestriction
import ComplexGeometry.Surface.Inoue.Upper.Height

/-!
# Restricting local upper half-plane presentations to a tube
-/

public section

open Function Set TopologicalSpace
open scoped Manifold ContDiff

namespace ComplexGeometry

variable {B X E I : Type*} [TopologicalSpace B] [ChartedSpace ℂ B]
  [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace I] [ChartedSpace I X] {C : ModelWithCorners ℂ E I}

/-- Replace a parameter curve by a biholomorphic copy of it. -/
theorem IsUpperFamilyCover.reparametrize {A : Type*} [TopologicalSpace A] [ChartedSpace ℂ A]
    {π : X → B} {p : InouePlane × B → X} (h : IsUpperFamilyCover C π p)
    (e : A ≃ₘ^∞⟮𝓘(ℂ),𝓘(ℂ)⟯ B) :
    IsUpperFamilyCover C (e.symm ∘ π) (p ∘ Prod.map id e) := by
  let j := (Diffeomorph.refl 𝓘(ℂ,ℂ × ℂ) InouePlane ∞).prodCongr e
  refine ⟨h.onto.comp j.surjective, h.covering.comp_homeomorph j.toHomeomorph,
    fun z ↦ (j.isLocalDiffeomorph z).comp _ _ (h.chart _), fun z ↦ ?_, fun a ↦ h.orbits (e a)⟩
  exact (congrArg e.symm (h.over (z.1,e z.2))).trans (e.symm_apply_apply z.2)

variable {π : C(X,B)} {V : Opens B}

theorem UpperPatch.exists_upperFamilyCover_tube (P : UpperPatch C π) (h : P.base ≤ V) :
    ∃ p : InouePlane × openWithin P.base V →
        fiberTube (continuous_tubeProjection π.continuous V) (openWithin P.base V),
      IsUpperFamilyCover C (tubeProjection (continuous_tubeProjection π.continuous V)
        (openWithin P.base V)) p := by
  have hs : P.region ≤ fiberTube π.continuous V := fun _ hx ↦ h hx
  let e := openWithinEquiv 𝓘(ℂ) h
  let d := openWithinEquiv C hs
  have hh := P.isUpperFamilyCover.reparametrize e
  exact ⟨_, hh.transport d.symm rfl⟩

/-- Presentations on neighborhoods of points of `V` suffice. The
chosen neighborhoods need not already be contained in `V`. -/
theorem isLocallyUpperFamily_tube_of_patches (h : ∀ b ∈ V, ∃ P : UpperPatch C π, b ∈ P.base) :
    IsLocallyUpperFamily C
      (⟨tubeProjection π.continuous V, continuous_tubeProjection _ _⟩ :
        C(fiberTube π.continuous V,V)) := by
  apply isLocallyUpperFamily_iff.mpr
  intro b
  obtain ⟨P,hb⟩ := h b.val b.property
  let Q := P.restrict (show P.base ⊓ V ≤ P.base from inf_le_left)
  exact ⟨openWithin Q.base V, ⟨hb,b.property⟩, Q.exists_upperFamilyCover_tube
    (show Q.base ≤ V from inf_le_right)⟩

theorem IsLocallyUpperFamily.tube (h : IsLocallyUpperFamily C π) (V : Opens B) :
    IsLocallyUpperFamily C
      (⟨tubeProjection π.continuous V, continuous_tubeProjection _ _⟩ :
        C(fiberTube π.continuous V,V)) :=
  isLocallyUpperFamily_tube_of_patches (fun b _ ↦ h b)

end ComplexGeometry
