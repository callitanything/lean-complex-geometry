module

public import ComplexGeometry.Fibration.Residue.Pairing.PairingLifts
public import ComplexGeometry.LineBundle.Frame.LocalFrame

/-!
# Local determination of the pairing by an epimorphism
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

variable [FiniteDimensional ℂ F] [IsManifold 𝓘(ℂ,F) ∞ Y]
  {s : A.sectionsOn U} {g : P ⟶ (canonicalLine F U).moduleSheaf}
  {u v : (A.homLine (R.homLine (canonicalLine F Y))).sectionsOn (up U W)}
  (hs : ∀ x, s.val x ≠ 0)
  (he : Epi ((resF W _).map f))

include he hs in
theorem IsFirstPairing.unique (hu : IsFirstPairing hp ρ s f g u)
    (hv : IsFirstPairing hp ρ s f g v) : u = v := by
  apply Subtype.ext
  funext y
  let x := (upEquiv F U W).symm y
  let T := R.domain (R.indexAt y.val)
  let r := R.localFrame (le_refl T)
  obtain ⟨V,i,j,hx,t,ht⟩ := lift_firstLineIso hp ρ he x.property (R.mem_domain y.val) r
  let x' : V := ⟨x.val,hx⟩
  have hr : (R.restrictSections i r).val (upEquiv F U V x') ≠ 0 :=
    R.localFrame_ne_zero (le_refl T) ⟨y.val,R.mem_domain y.val⟩
  have h := (hu j _ t ht x').symm.trans (hv j _ t ht x')
  exact mul_right_cancel₀ (hs x'.val) (mul_right_cancel₀ hr h)

include he hs in
theorem existsUnique_firstPairing
    (ψ : restrict W (holomorphicFirstDirectImage (contMDiff_tubeProjection hp U)) ≅
      restrict W (canonicalLine F U).moduleSheaf)
    (h : (resF W _).map f ≫ ψ.hom = (resF W _).map g) :
    ∃! u : (A.homLine (R.homLine (canonicalLine F Y))).sectionsOn (up U W),
      IsFirstPairing hp ρ s f g u ∧ ∀ x, u.val x ≠ 0 := by
  have hu := isFirstPairing hp ρ hs h
  exact ⟨_,⟨hu,firstPairing_ne_zero hp ρ hs ψ⟩,fun _ hv ↦
    IsFirstPairing.unique hp ρ hs he hv.1 hu⟩

end HolomorphicOpen

end ComplexGeometry
