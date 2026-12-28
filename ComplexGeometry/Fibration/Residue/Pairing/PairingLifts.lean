module

public import ComplexGeometry.Fibration.Residue.Pairing.FirstPairing
public import ComplexGeometry.Sheaf.Module.Gluing.OpenImageLift

/-!
# Evaluating the pairing on representatives of the first image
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

  {P : SheafOfModules.{0} (holomorphicStructureSheaf F U)}
  {f : P ⟶ holomorphicFirstDirectImage (contMDiff_tubeProjection hp U)}

/-- Lift a prescribed ambient representative locally wherever the restricted
morphism to the first image is an epimorphism. -/
theorem lift_firstLineIso (he : Epi ((resF W _).map f)) {x : U} (hx : x ∈ W)
    {T : Opens Y} (ht : x.val ∈ T) (r : R.sectionsOn T) :
    ∃ (V : Opens U) (i : up U V ≤ T), V ≤ W ∧ x ∈ V ∧
      ∃ t : Sec P V, action f V t =
        action (firstLineIso hp ρ U).hom V (R.restrictSections i r) := by
  let φ := (firstLineIso hp ρ U).hom
  let r' := R.restrictSections (Stein.Open.cut U T) r
  obtain ⟨V,i,hv,hxv,t,h⟩ := lift_of_epi_restrict he hx
    (show x ∈ down U T from ht) (action φ (down U T) r')
  refine ⟨V,(up_mono U i).trans (Stein.Open.cut U T),hv,hxv,t,?_⟩
  exact h.trans (action_res φ i r').symm

variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ Y]
  {s : A.sectionsOn U}
  {g : P ⟶ (canonicalLine F U).moduleSheaf}
  {ψ : restrict W (holomorphicFirstDirectImage (contMDiff_tubeProjection hp U)) ≅
    restrict W (canonicalLine F U).moduleSheaf}

/-- The value of a local pairing is prescribed on representatives of the
first image on every smaller open. -/
def IsFirstPairing (s : A.sectionsOn U) (f : P ⟶ holomorphicFirstDirectImage
    (contMDiff_tubeProjection hp U)) (g : P ⟶ (canonicalLine F U).moduleSheaf)
    (u : (A.homLine (R.homLine (canonicalLine F Y))).sectionsOn (up U W)) : Prop :=
  ∀ ⦃V : Opens U⦄ (i : V ≤ W) (r : R.sectionsOn (up U V)) (t : Sec P V),
    action f V t = action (firstLineIso hp ρ U).hom V r →
    ∀ x : V, (show (canonicalLine F U).sectionsOn V from action g V t).val x =
      u.val (upEquiv F U W (Opens.inclusion i x)) * s.val x.val * r.val (upEquiv F U V x)

theorem isFirstPairing (hs : ∀ x, s.val x ≠ 0)
    (h : (resF W _).map f ≫ ψ.hom = (resF W _).map g) :
    IsFirstPairing hp ρ s f g (firstPairing hp ρ hs ψ) := by
  intro V i r t ht x
  have ha := onSections_of_factor h i t
  rw [ht,firstLineIso_hom_apply] at ha
  rw [← ha]
  exact firstPairing_apply hp ρ hs ψ i r x

end HolomorphicOpen

end ComplexGeometry
