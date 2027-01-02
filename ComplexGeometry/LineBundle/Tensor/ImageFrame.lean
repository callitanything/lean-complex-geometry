module

public import ComplexGeometry.LineBundle.Tensor.FrameIsoOver
import ComplexGeometry.Sheaf.DirectImage.Local.ImageEquivTransition
public import ComplexGeometry.Sheaf.Coherent.Grauert
public import ComplexGeometry.Sheaf.DirectImage.Local.LocalDerivedMap

/-!
# Transitions of a pulled back frame on higher direct images
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open CategoryTheory Opposite Oka.Transfer Oka.Grauert.Locality
open HolomorphicModule OpenImage

namespace LineCocycle

variable {E F ι κ ν : Type*} {X Y : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [TopologicalSpace X] [ChartedSpace E X]
  [TopologicalSpace Y] [ChartedSpace F Y] {p : X → Y} (hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ p)
  (K : LineCocycle E X κ) (L : LineCocycle F Y ι) (q : ℕ)
  {U V : Opens Y} {i j : ι}

local notation "πp" => TopCat.ofHom (ContinuousMap.mk p hp.continuous)
local notation "res" => Oka.Stein.Open.restrict

theorem pull_frameFactor (hi : U ≤ L.domain i) (hj : U ≤ L.domain j) :
    (show HolomorphicFunction E (pre πp U) from
      pull (holomorphicStructureMap hp) U (L.frameFactor hi hj)) =
    (L.pullback hp).frameFactor (i := i) (j := j) (pre_le πp hi) (pre_le πp hj) := by
  ext x
  exact (L.frameFactor_apply hi hj ⟨p x.val,x.property⟩).trans
    ((L.pullback hp).frameFactor_apply (i := i) (j := j) (pre_le πp hi) (pre_le πp hj) x).symm

/-- Tensor by the pulled back frame, then take a higher direct image. -/
def tensorImageFrameIso (h : U ≤ L.domain i) :
    res U (higherDirectImage hp K.moduleSheaf q) ≅
      res U (higherDirectImage hp (K.tensor (L.pullback hp)).moduleSheaf q) :=
  imageIso (holomorphicStructureMap hp) U q
    (K.tensorFrameIsoOver (L.pullback hp) (i := i) (pre_le πp h))

theorem tensorImageFrameIso_res (h : U ≤ L.domain i) (r : V ≤ U)
    (s : onOpen (higherDirectImage hp K.moduleSheaf q) V) :
    equivOn (K.tensorImageFrameIso hp L q h) r s =
      equivOn (K.tensorImageFrameIso hp L q (r.trans h)) le_rfl s :=
  equivOn_imageIso_restrict hp q r _ _
    (K.tensorFrameIsoOver_restrictsTo (L.pullback hp) (i := i) (pre_le πp h) (pre_le πp r)) s

theorem tensorImageFrameIso_change (hi : U ≤ L.domain i) (hj : U ≤ L.domain j)
    (s : onOpen (higherDirectImage hp K.moduleSheaf q) U) :
    equivOn (K.tensorImageFrameIso hp L q hi) le_rfl s = L.frameFactor hi hj •
      equivOn (K.tensorImageFrameIso hp L q hj) le_rfl s := by
  unfold tensorImageFrameIso
  apply equivOn_imageIso_smul
  have he := K.tensorFrameIsoOver_change (L.pullback hp) (i := i) (j := j)
    (pre_le πp hi) (pre_le πp hj)
  rw [← L.pull_frameFactor hp hi hj] at he
  exact he

end LineCocycle

end ComplexGeometry
