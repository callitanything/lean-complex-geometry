module

public import ComplexGeometry.LineBundle.Frame.RestrictedLineIso
public import ComplexGeometry.LineBundle.Canonical.HolomorphicOpenCanonical

/-!
# The multiplier of a local map to the canonical line in ambient coordinates
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace HolomorphicOpen

open LineCocycle OpenImage

variable {E ι : Type*} {X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {R : LineCocycle E X ι} {U : Opens X} {V W : Opens U}
  {M : SheafOfModules.{0} (holomorphicStructureSheaf E U)}
  (θ : (functor E U).obj R.moduleSheaf ≅ M)
  (ψ : restrict W M ≅ restrict W (canonicalLine E U).moduleSheaf)

/-- Transfer an isomorphism to the canonical line of the ambient manifold. -/
def toCanonicalIso : ((R.restrict U).restrict W).Iso
    (((canonicalLine E X).restrict U).restrict W) :=
  (isoOfRestrictedModules
    ((resF W _).mapIso ((lineIso R U).symm ≪≫ θ) ≪≫ ψ)).trans
      ((canonicalLineIso E U).symm.pullback contMDiff_subtypeVal)

/-- The corresponding section on the image of the smaller open. -/
def canonicalMultiplier : (R.homLine (canonicalLine E X)).sectionsOn (up U W) :=
  (lineSections _ U W).symm (toCanonicalIso θ ψ).hom

theorem canonicalMultiplier_ne_zero (x : up U W) :
    (canonicalMultiplier θ ψ).val x ≠ 0 :=
  (toCanonicalIso θ ψ).ne_zero ((upEquiv E U W).symm x)

theorem canonicalMultiplier_apply (i : V ≤ W) (r : R.sectionsOn (up U V)) (x : V) :
    (show (canonicalLine E U).sectionsOn V from onSections ψ.hom i (action θ.hom V r)).val x =
      (canonicalMultiplier θ ψ).val (upEquiv E U W (Opens.inclusion i x)) *
        r.val (upEquiv E U V x) := by
  let φ := (resF W _).mapIso ((lineIso R U).symm ≪≫ θ) ≪≫ ψ
  let r' := lineSections R U V r
  have h := isoOfRestrictedModules_apply φ i r' x
  have ha : onSections φ.hom i r' = onSections ψ.hom i (action θ.hom V r) := by
    unfold φ
    erw [CategoryTheory.Iso.trans_hom, Functor.mapIso_hom, onSections_comp, onSections_global]
    rfl
  rw [ha] at h
  have he : (canonicalMultiplier θ ψ).val (upEquiv E U W (Opens.inclusion i x)) =
      (isoOfRestrictedModules φ).hom.val (Opens.inclusion i x) := by
    change (1 : ℂ)⁻¹ * _ = _
    rw [inv_one, one_mul]
    rfl
  rw [he]
  exact h

end HolomorphicOpen

end ComplexGeometry
