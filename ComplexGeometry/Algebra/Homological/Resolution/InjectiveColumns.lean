module

public import ComplexGeometry.Algebra.Homological.Resolution.ExactInjectiveRows
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Preadditive.Injective.Resolution
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Injective resolutions obtained from the three projections
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex

namespace ComplexGeometry

universe v u

namespace InjectiveHorseshoe

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
  {S : ShortComplex C} (h : S.ShortExact)

open HomologicalComplex

variable (P : ShortComplex C ⥤ C) [P.PreservesZeroMorphisms]
  [PreservesFiniteLimits P] [PreservesFiniteColimits P]

def column : CochainComplex C ℕ :=
  (P.mapHomologicalComplex (ComplexShape.up ℕ)).obj (complex h)

omit [PreservesFiniteLimits P] [PreservesFiniteColimits P] in
theorem column_d (n : ℕ) :
    (column h P).d n (n+1) = P.map (differential h n) := by
  change P.map ((complex h).d n (n+1)) = _
  rw [complex_d]
  rfl

theorem column_exact (n : ℕ) : (column h P).ExactAt (n+1) := by
  rw [exactAt_iff' _ n (n+1) (n+2) (by simp) (by simp)]
  have he := (exact_differential h n).map P
  simp only [sc',shortComplexFunctor',column_d]
  exact he

def augmentation : (CochainComplex.single₀ C).obj (P.obj S) ⟶ column h P :=
  (CochainComplex.fromSingle₀Equiv _ _).symm ⟨P.map (inclusion h),by
    rw [column_d]
    exact (P.map_comp (inclusion (syzygies h 0).property) (differential h 0)).symm.trans
      ((congrArg P.map (inclusion_differential h 0)).trans (P.map_zero _ _))⟩

omit [PreservesFiniteLimits P] [PreservesFiniteColimits P] in
theorem augmentation_f_zero : (augmentation h P).f 0 = P.map (inclusion h) := by
  unfold augmentation
  exact CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

theorem augmentation_quasiIso : QuasiIso (augmentation h P) := by
  constructor
  intro n
  cases n with
  | zero =>
    rw [CochainComplex.quasiIsoAt₀_iff,ShortComplex.quasiIso_iff_of_zeros]
    · constructor
      · simp only [shortComplexFunctor',augmentation_f_zero,column_d]
        exact (exact_inclusion h 0).map P
      · have := mono_inclusion h
        simp only [shortComplexFunctor',augmentation_f_zero]
        exact inferInstanceAs (Mono (P.map (inclusion h)))
    · rfl
    · rfl
    · exact (column h P).shape 0 0 (by simp)
  | succ n =>
    rw [quasiIsoAt_iff_exactAt]
    · exact column_exact h P n
    · exact CochainComplex.exactAt_succ_single_obj _ _

def resolution (hi : ∀ T : ShortComplex C, Injective (P.obj (splitRow T))) :
    InjectiveResolution (P.obj S) where
  cocomplex := column h P
  injective := fun n ↦ hi (syzygies h n).val
  ι := augmentation h P
  quasiIso := augmentation_quasiIso h P

end InjectiveHorseshoe

end ComplexGeometry
