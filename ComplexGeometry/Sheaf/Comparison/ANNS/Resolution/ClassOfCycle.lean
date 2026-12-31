module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Resolution.IteratedBoundary
public import ANNS.ChapterI.NonnegativeCohomologyRepresentatives
public import ANNS.ChapterII.LocalDRModel
public import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# The class of a closed section by iterated connecting maps

For a resolution whose sections are computed by a concrete complex, the class of
a closed element is the image of the element under the iterated connecting maps
of the sheaves of cycles, times the sign `(-1)^(q(q+1)/2)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open ANNS ANNS.ChapterII ANNS.ChapterII.ResolutionCycles ANNS.ChapterII.ResolutionSign
open ANNS.ChapterII.LocalDeRham ANNS.ChapterII.SheafModules
open scoped Manifold ContDiff

namespace ComplexGeometry.ResolutionBoundary

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
  [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]
  {D : Diagram E X}

attribute [local instance] ANNS.ChapterII.sections_additive lemma_3_69

variable {T : SheafOfModules.{0} (Coeff X) ⥤ ModuleCat.{0} (RingOf X)} [T.Additive]
  {L : ℕ → Type} [∀ n, AddCommGroup (L n)] [∀ n, Module ℂ (L n)]
  {δ : ∀ n, L n →ₗ[ℂ] L (n + 1)} (sq : ∀ n x, δ (n + 1) (δ n x) = 0)

/-- The comparison sends the class of a cycle `y` to the class of the closed
element `c` with the same underlying element. -/
theorem homology_class (m : D.Model T δ) (q : ℕ) (y : (D.sections T).cycles q)
    (c : NonnegativeCohomology.cycles δ q)
    (hc : m.e q ((D.sections T).iCycles q y) = c.val) :
    m.homology sq q ((D.sections T).homologyπ q y) =
      NonnegativeCohomology.classOf δ sq q c := by
  let F := toComplex X
  let K := D.sections T
  let N := NonnegativeCohomology.complex δ sq
  let y' : F.obj (K.cycles q) := y
  let u : N.cycles q := ((K.sc q).mapCyclesIso F).inv ≫ HomologicalComplex.cyclesMap (m.iso sq).hom q |>.hom y'
  have hu : N.homologyπ q u = NonnegativeCohomology.homologyClass δ sq q c := by
    refine congrArg (N.homologyπ q) ?_
    apply (ModuleCat.mono_iff_injective (N.iCycles q)).mp inferInstance
    have h₁ : (((K.sc q).map F).iCycles) (((K.sc q).mapCyclesIso F).inv y') =
        F.map (K.iCycles q) y' := by
      have h := (Iso.eq_inv_comp ((K.sc q).mapCyclesIso F)).mpr
        ((K.sc q).mapCyclesIso_hom_iCycles F)
      exact (ConcreteCategory.congr_hom h y').symm
    have h₂ := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i (m.iso sq).hom q)
      (((K.sc q).mapCyclesIso F).inv y')
    refine h₂.trans ((congrArg ((m.iso sq).hom.f q) h₁).trans (hc.trans ?_))
    exact (HomologicalComplex.i_cyclesMk (K := N) c.val (q + 1) (CochainComplex.next ℕ q) _).symm
  refine Eq.trans ?_ ((congrArg (NonnegativeCohomology.homologyEquiv δ sq q) hu).trans
    (NonnegativeCohomology.homologyEquiv_homologyClass δ sq q c))
  refine congrArg (NonnegativeCohomology.homologyEquiv δ sq q) ?_
  have h₁ := ConcreteCategory.congr_hom ((K.sc q).map_homologyπ_comp_mapHomologyIso_inv F) y'
  have h₂ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality (m.iso sq).hom q)
    (((K.sc q).mapCyclesIso F).inv y')
  exact (congrArg (homologyMap (m.iso sq).hom q) h₁).trans h₂

variable [PreservesFiniteLimits T] {A : SheafOfModules.{0} (Coeff X)} {a : A ⟶ D.K.X 0}

/-- The comparison sends the iterated connecting map of a section `z` of the sheaf
of cycles to the sign `(-1)^(q(q+1)/2)` times the class of the closed element `c`
with the same underlying element. The square of the sign is one. -/
theorem compare_iterate (m : D.Model T δ) (h : IsAcyclicResolution T D.K a) (q : ℕ)
    (z : T.obj (D.K.cycles q)) (c : NonnegativeCohomology.cycles δ q)
    (hc : m.e q (T.map (D.K.iCycles q) z) = c.val) :
    m.compare sq h q ((T.rightDerived q).map (h.augmentation T).inv
      (iterate T h.exact q 0 q (Nat.zero_add q) z)) =
        sign q • NonnegativeCohomology.classOf δ sq q c := by
  let y : (D.sections T).cycles q := (cyclesComparison T D.K q).hom z
  have hy : m.e q ((D.sections T).iCycles q y) = c.val :=
    (congrArg (m.e q) (ConcreteCategory.congr_hom (cyclesComparison_i T D.K q) z)).trans hc
  have h₁ := ConcreteCategory.congr_hom (iterate_canonical T h q) z
  refine (congrArg (m.homology sq q) h₁).trans ?_
  exact (map_zsmul (m.homology sq q) (sign q) ((D.sections T).homologyπ q y)).trans
    (congrArg (sign q • ·) (homology_class sq m q y c hy))

end ComplexGeometry.ResolutionBoundary
