module

public import ComplexGeometry.Sheaf.Cohomology.Cech.Connecting
-- The sections of the sheaf of principal parts have no public description of their
-- restriction, so the proofs unfold the vendored definition.
import all TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.PrincipalParts
public import ANNS.ChapterII.OrderedCech
public import ComplexGeometry.Curve.Divisor.DivisorCech
public import ComplexGeometry.Curve.Residue.Trace.Disc
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Tactic.ENatToNat
public import TauCeti.Analysis.Complex.RiemannSurface.Divisor.Cohomology.MittagLeffler
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Classes of principal parts as connecting classes

The class of a principal part at a point is defined with Čech cohomology. It is the
connecting class, in the cohomology of additive sheaves, of the section of the sheaf of
principal parts. A meromorphic function with this principal part gives a lift on a disc
and zero gives a lift outside the point.
-/

@[expose] public noncomputable section

open TopologicalSpace IsManifold CategoryTheory CategoryTheory.Limits Opposite Set Filter Metric
open scoped ContDiff Manifold Topology Real
open TauCeti.RiemannSurface TauCeti.Topology ComplexGeometry.CechComparison
open ComplexGeometry.CurveDivisor ComplexGeometry.LineCocycle

namespace ComplexGeometry.ResidueTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {M : Type} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  [T2Space M] [CompactSpace M] {ι : Type*} {L : LineCocycle ℂ M ι}
  (D : Function.locallyFinsupp M ℤ) (i : (CurveDivisor.line D).Iso L)

/-- Functions bounded by a divisor as sections of the line, in additive sheaves. -/
def divisorMap : forgetSheaf.obj (divisorSheaf (toWeil D)) ⟶ additiveSheaf L.moduleSheaf :=
  forgetSheaf.map (divisorSheafIso D).inv ≫ additiveSheafMap i.hom.moduleMap

theorem divisorCechEquivOfIso_eq (y : divisorCechCohomology (toWeil D) 1) :
    divisorCechEquivOfIso D i 1 y =
      Sheaf.H.map (divisorMap D i) 1 (comparison (X := TopCat.of M) 1 (divisorSheaf (toWeil D)) y) := by
  have h := comparison_naturality (X := TopCat.of M) 1 (divisorSheafIso D).inv y
  refine Eq.trans ?_ (Sheaf.H.map_comp_apply (forgetSheaf.map (divisorSheafIso D).inv)
    (additiveSheafMap i.hom.moduleMap) _).symm
  exact congrArg (Sheaf.H.map (additiveSheafMap i.hom.moduleMap) 1) h

variable {D} {E : TauCeti.AlgebraicGeometry.WeilDivisor M} (hE : toWeil D ≤ E)
  (μ : PrincipalParts.boundedBy (toWeil D) E)

/-- A family of principal parts as a section over the whole space. -/
def principalSection : (principalPartsSheaf (toWeil D) E).obj.obj (op ⊤) :=
  (principalPartsSheafSectionsEquiv (toWeil D) E ⊤).symm fun x ↦
    PrincipalParts.toBoundedFamily (toWeil D) E μ x.val

theorem mittagLeffler_eq (hT : ((principalPartsSequence hE).map forgetSheaf).ShortExact) :
    divisorCechEquivOfIso D i 1 (mittagLefflerConnecting (toWeil D) μ) =
      Sheaf.H.map (divisorMap D i) 1 (Sheaf.H.δ hT 0 1 rfl
        ((Sheaf.H.equiv₀ _ (isTerminalTop (α := Opens (TopCat.of M)))).symm (principalSection μ))) := by
  have h₁ : mittagLefflerConnecting (toWeil D) μ =
      (principalPartsSequence_shortExact hE).cechCohomologyδ 0
        (cechZero (X := TopCat.of M) (principalPartsSheaf (toWeil D) E) (principalSection μ)) := by
    rw [mittagLefflerConnecting_eq hE,principalPartsConnecting_def]
    refine congrArg ((principalPartsSequence_shortExact hE).cechCohomologyδ 0) ?_
    exact principalPartsCechIso_hom_apply _ (principalSection μ) fun x ↦
      congrFun ((principalPartsSheafSectionsEquiv (toWeil D) E ⊤).apply_symm_apply _) ⟨x,_root_.trivial⟩
  rw [divisorCechEquivOfIso_eq,h₁]
  exact congrArg (Sheaf.H.map (divisorMap D i) 1)
    (comparison_δ (X := TopCat.of M) (principalPartsSequence_shortExact hE) hT (principalSection μ))

omit [IsManifold 𝓘(ℂ) ∞ M] [T2Space M] in
/-- The principal part at a point of an open set. -/
theorem principalSection_value (U : Opens M) (x : U) :
    (principalPartsSheafSectionsEquiv (toWeil D) E U
      ((principalPartsSheaf (toWeil D) E).obj.map (homOfLE le_top).op (principalSection μ)) x :
        LocalPrincipalPart (toWeil D) x.val) = (μ : PrincipalParts (toWeil D)) x.val :=
  PrincipalParts.coe_toBoundedFamily_apply μ x.val

omit [IsManifold 𝓘(ℂ) ∞ M] in
/-- Outside a point where the principal parts are concentrated the section is zero. -/
theorem principalSection_pointComplement {p : M} (hμ : ∀ x, x ≠ p → (μ : PrincipalParts (toWeil D)) x = 0) :
    ANNS.ChapterII.OrderedCech.res (forgetSheaf.obj (principalPartsSheaf (toWeil D) E)).obj
      (le_top : pointComplement p ≤ ⊤) (principalSection μ) = 0 := by
  apply (principalPartsSheafSectionsEquiv (toWeil D) E (pointComplement p)).injective
  funext x
  apply Subtype.ext
  exact (PrincipalParts.coe_toBoundedFamily_apply μ x.val).trans (hμ x.val x.property)

/-- A function on `U` with the given principal parts comes, outside the point, from a
section bounded by `D`. -/
theorem exists_difference {p : M} (hμ : ∀ x, x ≠ p → (μ : PrincipalParts (toWeil D)) x = 0)
    {U : Opens M} (f : (divisorSheaf E).obj.obj (op U))
    (hf : (principalPartsMap (toWeil D) E).hom.app (op U) f =
      (principalPartsSheaf (toWeil D) E).obj.map (homOfLE le_top).op (principalSection μ)) :
    ∃ a : (divisorSheaf (toWeil D)).obj.obj (op (U ⊓ pointComplement p)),
      (divisorSheafMapOfLE hE).hom.app (op (U ⊓ pointComplement p)) a =
        (divisorSheaf E).obj.map (homOfLE inf_le_left).op f := by
  let S := principalPartsSequence hE
  let V := U ⊓ pointComplement p
  let G := sheafToPresheaf (Opens.grothendieckTopology (TopCat.of M)) (ModuleCat.{0} ℂ) ⋙
    (evaluation (Opens (TopCat.of M))ᵒᵖ (ModuleCat.{0} ℂ)).obj (op V)
  have hS := principalPartsSequence_shortExact hE
  have he : (S.map G).Exact := hS.exact.map_of_mono_of_preservesKernel G hS.mono_f inferInstance
  refine (ShortComplex.moduleCat_exact_iff _).mp he ((divisorSheaf E).obj.map (homOfLE inf_le_left).op f) ?_
  have hn := ConcreteCategory.congr_hom ((principalPartsMap (toWeil D) E).hom.naturality
    (homOfLE (inf_le_left : V ≤ U)).op) f
  refine hn.trans ((congrArg ((principalPartsSheaf (toWeil D) E).obj.map
    (homOfLE (inf_le_left : V ≤ U)).op) hf).trans ?_)
  have hz := congrArg ((principalPartsSheaf (toWeil D) E).obj.map
    (homOfLE (inf_le_right : V ≤ pointComplement p)).op) (principalSection_pointComplement μ hμ)
  let Pr := (principalPartsSheaf (toWeil D) E).obj
  have hc {A : Opens (TopCat.of M)} (h : V ≤ A) : Pr.map (homOfLE h).op
      (Pr.map (homOfLE le_top).op (principalSection μ)) = Pr.map (homOfLE le_top).op (principalSection μ) :=
    (ConcreteCategory.congr_hom (Pr.map_comp (homOfLE (le_top : A ≤ ⊤)).op (homOfLE h).op)
      (principalSection μ)).symm
  refine (hc inf_le_left).trans ((hc inf_le_right).symm.trans (hz.trans ?_))
  exact map_zero (ConcreteCategory.hom (Pr.map (homOfLE (inf_le_right : V ≤ pointComplement p)).op))

/-- The value of the difference, read in the line, at a point outside the divisor. -/
theorem divisorMap_value {V U : Opens M} (hV : V ≤ U) (a : (divisorSheaf (toWeil D)).obj.obj (op V))
    (f : (divisorSheaf E).obj.obj (op U))
    (ha : (divisorSheafMapOfLE hE).hom.app (op V) a = (divisorSheaf E).obj.map (homOfLE hV).op f)
    (x : V) (hx : D x.val = 0) (hx' : E x.val ≤ 0) :
    (show L.sectionsOn V from (divisorMap D i).hom.app (op V) a).val x =
      i.hom.val x.val * (divisorSheafSectionsEquiv E U f).val ⟨x.val,hV x.property⟩ := by
  let s : (CurveDivisor.line D).sectionsOn V := (divisorSheafIso D).inv.hom.app (op V) a
  have h₀ : (divisorSheafIso D).hom.hom.app (op V) s = a :=
    congrArg (fun k : divisorSheaf (toWeil D) ⟶ divisorSheaf (toWeil D) ↦ (k.hom.app (op V)).hom a)
      (divisorSheafIso D).inv_hom_id
  have h₁ : s.val x = (divisorSheafSectionsEquiv (toWeil D) V a).val x := by
    rw [← h₀,divisorSheafIso_hom_app]
    exact (divisorSectionsEquiv_apply D V s x hx).symm
  have h₂ : (divisorSheafSectionsEquiv (toWeil D) V a).val x =
      (divisorSheafSectionsEquiv E U f).val ⟨x.val,hV x.property⟩ := by
    have hm := congrArg (fun g ↦ (divisorSheafSectionsEquiv E V g).val x) ha
    rw [divisorSheafMapOfLE_app,divisorSheafSectionsEquiv_map] at hm
    exact (Set.indicator_of_mem (s := {y : V | E y ≤ 0}) hx' _).symm.trans hm
  exact congrArg (i.hom.val x.val * ·) (h₁.trans h₂)

omit [T2Space M] in
/-- Every principal part at `p` has a function representing it on a disc. -/
theorem exists_local_function {E : TauCeti.AlgebraicGeometry.WeilDivisor M}
    (μ : PrincipalParts.boundedBy (toWeil D) E) (p : M) :
    ∃ (R : ℝ), 0 < R ∧ closedBall (chartAt ℂ p p) R ⊆ (chartAt ℂ p).target ∧
      ∃ f : (divisorSheaf E).obj.obj (op (coordinateDisc p R)),
        (principalPartsMap (toWeil D) E).hom.app (op (coordinateDisc p R)) f =
          (principalPartsSheaf (toWeil D) E).obj.map (homOfLE le_top).op (principalSection μ) := by
  let z := chartAt ℂ p
  obtain ⟨W,hW,⟨f,hf⟩,hp⟩ := (TopCat.Presheaf.isLocallySurjective_iff _).mp
    (principalPartsMap_isLocallySurjective (D := toWeil D) (E := E)) ⊤ (principalSection μ) p trivial
  have ho : z.target ∩ z.symm ⁻¹' W ∈ 𝓝 (z p) :=
    (z.isOpen_inter_preimage_symm W.isOpen).mem_nhds
      ⟨z.map_source (mem_chart_source ℂ p),by
        rw [mem_preimage,z.left_inv (mem_chart_source ℂ p)]
        exact hp⟩
  obtain ⟨R,hR₀,hR⟩ := nhds_basis_closedBall.mem_iff.mp ho
  have hd : coordinateDisc p R ≤ W := fun x hx ↦ by
    have h := (hR (ball_subset_closedBall hx.2)).2
    rwa [mem_preimage,z.left_inv hx.1] at h
  refine ⟨R,hR₀,fun w hw ↦ (hR hw).1,(divisorSheaf E).obj.map (homOfLE hd).op f,?_⟩
  let Pr := (principalPartsSheaf (toWeil D) E).obj
  have hn := ConcreteCategory.congr_hom ((principalPartsMap (toWeil D) E).hom.naturality
    (homOfLE hd).op) f
  refine hn.trans ((congrArg (Pr.map (homOfLE hd).op) hf).trans ?_)
  exact (ConcreteCategory.congr_hom (Pr.map_comp (homOfLE hW).op (homOfLE hd).op) (principalSection μ)).symm

end ComplexGeometry.ResidueTrace
