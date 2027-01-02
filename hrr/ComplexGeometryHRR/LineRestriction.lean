module

public import ComplexGeometryHRR.PlaneThom
public import ComplexGeometryHRR.PlaneSign
public import ComplexGeometryHRR.LineModel
public import ComplexGeometryHRR.IntegerRelative
public import TauCeti.Topology.VectorBundle.Orientation.Complex.EulerClass
public import AtiyahSinger.Topology.ComplexLineChern
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

noncomputable section
open Bundle Module CategoryTheory TauCeti AtiyahSinger
namespace IndexInterop

variable {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℂ (E x)]
  [TopologicalSpace (TotalSpace ℂ E)] [FiberBundle ℂ E] [VectorBundle ℂ ℂ E]

local instance : TopologicalSpace (TotalSpace Unit E) := unitTopology E
local instance : ComplexBundle.IsFiniteRank E := line_finite E
local instance : VectorBundle ℝ ℂ E := VectorBundle.restrictScalars ℝ ℂ ℂ E

def toThom : TopPair.ofSubset (X := TopCat.of (TotalSpace Unit E))
    {v : TotalSpace Unit E | v.snd ≠ 0} ⟶ thomPair ℂ E :=
  subsetMap (toModel E).toContinuousMap (by
    intro v hv
    apply mem_zeroSectionCompl.mpr
    change v.snd ≠ 0
    exact hv)

def lineRelative : relativeSingularCohomology ℤ {v : TotalSpace Unit E | v.snd ≠ 0} 2 :=
  (integerIso Linear.preadditiveIntLinear {v : TotalSpace Unit E | v.snd ≠ 0} 2).hom
    (TopPair.singularCohomologyMap (toThom E) 2 (planeThom E))

theorem frame_ne (x : X) (e : E x ≃L[ℂ] ℂ) :
    Set.MapsTo (complexLineFiberMap E x e) ({0}ᶜ : Set LiftPlane)
      {v : TotalSpace Unit E | v.snd ≠ 0} := by
  intro z hz h
  change e.symm z.down = 0 at h
  exact hz (ULift.ext (e.symm.injective (h.trans e.symm.map_zero.symm)))

def fromPlane (x : X) : TopPair.ofSubset (X := TopCat.of LiftPlane) ({0}ᶜ : Set LiftPlane) ⟶
    TopPair.ofSubset (X := TopCat.of (E x)) ({0}ᶜ : Set (E x)) :=
  downPlane.complZeroPairIso.hom ≫ (realFrame E x).complZeroPairIso.inv

theorem frame_square (x : X) :
    subsetMap (complexLineFiberMap E x (lineFrame E x)) (frame_ne E x (lineFrame E x)) ≫
      toThom E = fromPlane E x ≫ fiberThomPairMap ℂ E x := by
  refine TopPair.hom_ext_of_fst _ (TopCat.ext fun (z : LiftPlane) ↦ ?_)
  simp only [toThom, fromPlane, TopPair.Hom.fst_comp, ConcreteCategory.comp_apply,
    subsetMap, TopPair.ofSubsetMap_fst_apply, ContinuousLinearEquiv.complZeroPairIso_hom_fst_apply,
    ContinuousLinearEquiv.complZeroPairIso_inv_fst_apply, fiberThomPairMap_fst_apply]
  change (⟨x,(lineFrame E x).symm z.down⟩ : TotalSpace ℂ E) = ⟨x,(realFrame E x).symm z.down⟩
  rw [realFrame_inv]

theorem plane_square (x : X) :
    fromPlane E x ≫ (realFrame E x).complZeroPairIso.hom = downPlane.complZeroPairIso.hom :=
  by rw [fromPlane, Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem line_restriction_pair (x : X) :
    TopPair.singularCohomologyMap
      (subsetMap (complexLineFiberMap E x (lineFrame E x)) (frame_ne E x (lineFrame E x))) 2
      (TopPair.singularCohomologyMap (toThom E) 2 (planeThom E)) =
        liftedOrientation.localCohomologyClass dim_lift := by
  rw [← TopPair.singularCohomologyMap_comp_apply, frame_square,
    TopPair.singularCohomologyMap_comp_apply, plane_thom_fiber,
    ← TopPair.singularCohomologyMap_comp_apply, plane_square, down_orientation]

theorem line_restriction (x : X) :
    relativeSingularCohomologyPullback ℤ (complexLineFiberMap E x (lineFrame E x))
      (frame_ne E x (lineFrame E x)) 2 (lineRelative E) = planeGenerator := by
  unfold lineRelative planeGenerator
  rw [← ModuleCat.comp_apply, integer_natural, ModuleCat.comp_apply, line_restriction_pair]

end IndexInterop
end
