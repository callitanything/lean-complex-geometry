module

public import ComplexGeometry.LineBundle.Morphism.HomOnOfFrame
public import ComplexGeometry.LineBundle.Canonical.CanonicalMultiplier
public import ComplexGeometry.Sheaf.Open.Structure.OpenStructureBoundary

/-!
# A local pairing of an ambient line with the first image of the structure module
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory CategoryTheory.Limits Opposite
open Oka Oka.Transfer Oka.Stein.Open Oka.Grauert.Locality

namespace HolomorphicOpen

open LineCocycle OpenImage

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [ChartedSpace E X]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [ChartedSpace F Y]
  {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {ι κ : Type*} {A : LineCocycle F Y ι} {R : LineCocycle F Y κ}
  (ρ : R.moduleSheaf ≅ holomorphicFirstDirectImage hp)
  {U : Opens Y} {V W : Opens U}

def firstLineIso (U : Opens Y) :
    (functor F U).obj R.moduleSheaf ≅ holomorphicFirstDirectImage (contMDiff_tubeProjection hp U) :=
  (functor F U).mapIso ρ ≪≫ firstStructureIso hp U

theorem firstLineIso_hom_apply (V : Opens U) (r : R.sectionsOn (up U V)) :
    action (firstLineIso hp ρ U).hom V r =
      action (firstStructureIso hp U).hom V (action ρ.hom (up U V) r) := rfl

variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ Y]
  {s : A.sectionsOn U} (hs : ∀ x, s.val x ≠ 0)
  (ψ : restrict W (holomorphicFirstDirectImage (contMDiff_tubeProjection hp U)) ≅
    restrict W (canonicalLine F U).moduleSheaf)

/-- Divide the local pairing by the chosen frame, working on the ambient open. -/
def firstPairing :
    (A.homLine (R.homLine (canonicalLine F Y))).sectionsOn (up U W) :=
  homOnOfFrame (L := A) (s := s) hs (V := up U W) (up_le U)
    (canonicalMultiplier (firstLineIso hp ρ U) ψ)

theorem firstPairing_ne_zero (x : up U W) : (firstPairing hp ρ hs ψ).val x ≠ 0 :=
  homOnOfFrame_ne_zero hs (up_le U) _ (canonicalMultiplier_ne_zero (firstLineIso hp ρ U) ψ) x

theorem firstPairing_apply (i : V ≤ W) (r : R.sectionsOn (up U V)) (x : V) :
    (show (canonicalLine F U).sectionsOn V from onSections ψ.hom i
      (action (firstStructureIso hp U).hom V (action ρ.hom (up U V) r))).val x =
      (firstPairing hp ρ hs ψ).val (upEquiv F U W (Opens.inclusion i x)) *
        s.val x.val * r.val (upEquiv F U V x) := by
  have h := canonicalMultiplier_apply (firstLineIso hp ρ U) ψ i r x
  rw [firstLineIso_hom_apply] at h
  rw [h]
  exact congrArg (· * r.val (upEquiv F U V x))
    (homOnOfFrame_mul hs (up_le U) (canonicalMultiplier (firstLineIso hp ρ U) ψ) _).symm

end HolomorphicOpen

end ComplexGeometry
