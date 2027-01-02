module

public import ComplexGeometryHRR.LineNormalization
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

def zeroMap : C(X, TotalSpace Unit E) :=
  ⟨fun x ↦ (⟨x, 0⟩ : TotalSpace Unit E), ComplexBundle.continuous_zero_section E⟩

theorem line_return :
    TopPair.singularCohomologyMap (toThom E) 2 ≫
      (integerIso Linear.preadditiveIntLinear {v : TotalSpace Unit E | v.snd ≠ 0} 2).hom ≫
      relativeSingularCohomologyToOrdinary ℤ {v : TotalSpace Unit E | v.snd ≠ 0} 2 ≫
      singularCohomologyPullback ℤ (zeroMap E) 2 =
    TauCeti.eulerClass (singularCoefficient ℤ) ℤ (singularCoefficient ℤ) ℂ E 2 ≫
      (integerAbs Linear.preadditiveIntLinear X 2).hom := by
  have hzero : TopCat.ofHom (zeroMap E) ≫ TopPair.Hom.fst (toThom E) = zeroSectionHom ℂ E := by
    apply TopCat.ext
    intro x
    rw [ConcreteCategory.comp_apply, toThom, subsetMap, TopPair.ofSubsetMap_fst_apply,
      zeroSectionHom_apply]
    rfl
  rw [eulerClass_def, ← Category.assoc (integerIso _ _ _).hom, integer_forget,
    Category.assoc, integer_abs_natural, ← Category.assoc,
    ← TopPair.singularCohomologyπ_naturality, Category.assoc,
    ← Category.assoc (TopCat.singularCohomologyMap _ _),
    ← TopCat.singularCohomologyMap_comp, hzero]
  exact (Category.assoc _ _ _).symm

theorem line_chern :
    AtiyahSinger.firstChernClass E (line_rank E) =
      lineSign • (integerAbs Linear.preadditiveIntLinear X 2).hom
        (complexEulerClass ℂ E (r := 0) (finrank_self ℂ)) := by
  have h := ConcreteCategory.congr_hom (line_return E) (planeThom E)
  simp only [ModuleCat.comp_apply] at h
  unfold AtiyahSinger.firstChernClass
  erw [← plane_thom_normalized, map_integer, map_integer]
  simpa only [complexEulerClass_def, VectorBundleOrientation.eulerClass_def,
    planeThom, underlyingPlane, lineRelative, zeroMap] using congrArg (fun t ↦ lineSign • t) h

end IndexInterop
end
