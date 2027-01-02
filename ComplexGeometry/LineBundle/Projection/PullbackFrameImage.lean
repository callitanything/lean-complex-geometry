module

public import ComplexGeometry.Sheaf.DirectImage.FrameImage
public import ComplexGeometry.LineBundle.Sheaf.RecoverFrame
public import ComplexGeometry.LineBundle.Frame.LocalFrame
public import ComplexGeometry.LineBundle.Pullback.Basic

/-!
# Local comparison of the higher direct images of a pulled back line
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Limits Oka.Transfer Oka.Stein.Open

namespace LineCocycle

open OpenImage

variable {E F : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y] {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  {ι : Type*} (L : LineCocycle F Y ι) {U : Opens Y} {i : ι}

local notation "O" => SheafOfModules.unit (holomorphicStructureSheaf E X)
local notation "T" => pre (TopCat.ofHom (ContinuousMap.mk p hp.continuous)) U

/-- Trivializing a pulled back line on a tube in higher direct images. -/
def pullbackFrameImageIso (h : U ≤ L.domain i) (q : ℕ) :
    Oka.Stein.Open.restrict U (higherDirectImage hp O q) ≅
      Oka.Stein.Open.restrict U (higherDirectImage hp (L.pullback hp).moduleSheaf q) :=
  frameImageIso hp (U := U) ((L.pullback hp).isFrame_of_ne_zero
    ((L.pullback hp).localFrame_ne_zero (U := T) (i := i) (fun _ hx ↦ h hx))) q

theorem subsingleton_pullbackImageStalk (y : Y) (q : ℕ)
    (h : Subsingleton (moduleStalk (higherDirectImage hp O q) y)) :
    Subsingleton (moduleStalk (higherDirectImage hp (L.pullback hp).moduleSheaf q) y) :=
  subsingleton_imageStalk_of_frame hp
    ((L.pullback hp).isFrame_of_ne_zero
      ((L.pullback hp).localFrame_ne_zero (i := L.indexAt y) le_rfl)) (L.mem_domain y) q h

end LineCocycle

end ComplexGeometry
