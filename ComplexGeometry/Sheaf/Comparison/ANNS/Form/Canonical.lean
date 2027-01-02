module

public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Dolbeault
import ComplexGeometry.Sheaf.Comparison.ANNS.Bundle.EncodingNaturality
public import ComplexGeometry.Sheaf.HolomorphicForm.TopDegree
public import ComplexGeometry.Sheaf.Comparison.ANNS.Form.Regular

/-!
# Top forms and the canonical line

In top degree the comparison of scalar forms agrees with the earlier one
for the canonical line, when top forms are evaluated on the basis given by
the coordinates. The constant is one.
-/

public noncomputable section

open scoped ContDiff Manifold
open ANNS.ChapterIII.ComplexGeometry ANNS.ChapterIII.ComplexTangent
open HolBundle HolBundle.Presentation
open ComplexGeometry TopologicalSpace IsManifold CategoryTheory Opposite Module exteriorPower

namespace ComplexGeometry.ANNSComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

/-- The basis whose coordinates under `e` are the standard ones. -/
@[expose] def coordinateBasis : Basis (Fin n) ℂ E := (Pi.basisFun ℂ (Fin n)).map e.symm.toLinearEquiv

/-- The image of a coordinate basis vector is the corresponding standard basis vector. -/
theorem coordinateBasis_apply (i : Fin n) : e (coordinateBasis e i) = Pi.single i 1 := by
  rw [coordinateBasis,Basis.map_apply,Pi.basisFun_apply]
  exact e.apply_symm_apply _

/-- The increasing enumeration of all `n` indices is the identity. -/
theorem fullEnumeration_apply (s : Set.powersetCard (Fin n) n) (i : Fin n) :
    Set.powersetCard.ofFinEmbEquiv.symm s i = i := by
  have h : StrictMono (Set.powersetCard.ofFinEmbEquiv.symm s) := OrderEmbedding.strictMono _
  have hr : Set.range (Set.powersetCard.ofFinEmbEquiv.symm s) = Set.range (id : Fin n → Fin n) := by
    rw [(Finite.injective_iff_surjective.mp h.injective).range_eq,Set.range_id]
  exact congrFun ((h.range_inj_of_wellFoundedLT strictMono_id).mp hr) i

/-- The single coordinate of a top form is its value on the basis. -/
theorem topEquiv_formCoordinates (c : H (n.choose n)) (i : Fin (n.choose n)) :
    HolomorphicForm.topEquiv (coordinateBasis e) (formCoordinates E e n c) = c i := by
  let K := (Exterior.pack n n).toLinearMap.comp (exteriorPower.map n (covectorPack n).toLinearMap)
  have h : (HolomorphicForm.topEquiv (coordinateBasis e)).toLinearMap.comp
      (formModelEquiv E e n).toLinearMap = (LinearMap.proj i).comp K := by
    apply exteriorPower.linearMap_ext
    ext f
    change formModelEquiv E e n (ιMulti ℂ n f) (coordinateBasis e) =
      Exterior.pack n n (exteriorPower.map n (covectorPack n).toLinearMap (ιMulti ℂ n f)) i
    rw [formModelEquiv_ιMulti,map_apply_ιMulti,Exterior.pack_apply]
    refine (Matrix.det_transpose _).symm.trans (congrArg Matrix.det ?_)
    ext a b
    change f a (e (coordinateBasis e b)) = covectorPack n (f a) _
    rw [covectorPack_apply,fullEnumeration_apply,coordinateBasis_apply]
  obtain ⟨u,rfl⟩ : ∃ u, K u = c :=
    ⟨((covectorPack n).exteriorPower n).symm ((Exterior.pack n n).symm c),by
      change Exterior.pack n n (((covectorPack n).exteriorPower n)
        (((covectorPack n).exteriorPower n).symm ((Exterior.pack n n).symm c))) = c
      rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]⟩
  refine (congrArg _ (formCoordinates_pack E e n u)).trans ?_
  exact LinearMap.congr_fun h u

end Model

section Match

variable {E : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {n r : ℕ} {e : E ≃L[ℂ] (Fin n → ℂ)} {ι : Type*} {L : LineCocycle E M ι} {V : M → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (Bundle.TotalSpace (Fin r → ℂ) V)]
  {P : HolBundle.Presentation (coordinateAtlas E M e) V r}

theorem matchIso_hom_app (C : PresentationMatch L P) (U : Opens M) (s : P.sheaf.val.obj (op U)) :
    C.matchIso.hom.val.app (op U) s = C.asLine U s := by
  change (((SheafOfModules.forget _).map C.matchIso.hom).app (op U)) s = _
  simp only [PresentationMatch.matchIso,Functor.preimageIso_hom,Functor.map_preimage]
  rfl

end Match

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable (M : Type) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
variable {n : ℕ} (e : E ≃L[ℂ] (Fin n → ℂ))

/-- The value on the basis of `e` is the coordinate in the preferred frame. -/
theorem topEquiv_value (y : M) (w : (Tangent.forms (pure E M e) n).V y) (i : Fin (n.choose n)) :
    HolomorphicForm.topEquiv (coordinateBasis e) (formModelEquiv E e n w) =
      (Tangent.forms (pure E M e) n).data.read y y w i := by
  classical
  let u : ∀ z, (Tangent.forms (pure E M e) n).V z := Function.update 0 y w
  have hu : u y = w := Function.update_self y w 0
  have h := formCoordinates_read E M e n y y (mem_chart_source E y) u
  rw [HolomorphicForm.inFrame_self,formValue,hu] at h
  rw [← h]
  exact topEquiv_formCoordinates e _ i

/-- The isomorphism with top forms, evaluated on the basis of `e`, is the
earlier isomorphism with the canonical line. -/
theorem omegaIso_topIso :
    omegaIso E M e n ≪≫ (SheafOfModules.restrictScalars (structureIso E M e).hom).mapIso
      (HolomorphicForm.topIso M (coordinateBasis e)) = canonicalIso E M e := by
  ext U s
  let V : Opens M := unop U
  let P := (Tangent.forms (pure E M e) n).data
  let t : P.sheaf.val.obj (op V) := s
  refine (congrArg ((HolomorphicForm.topIso M (coordinateBasis e)).hom.val.app (op V))
    (omegaIso_hom_app E M e n V t)).trans ?_
  refine (HolomorphicForm.topIso_hom_app (coordinateBasis e) V _).trans ?_
  refine Eq.trans ?_ (matchIso_hom_app (omegaMatch E M e) V t).symm
  apply Subtype.ext
  funext y
  exact topEquiv_value E M e y.val (P.predicate.ev t y) _

theorem scalarFormCoefficients_top :
    (SheafOfModules.restrictScalars (structureIso E M e).hom).mapIso
      (HolomorphicForm.topIso M (coordinateBasis e)) ≪≫ canonicalFormCoefficients E M e =
        scalarFormCoefficients E M e n := by
  rw [canonicalFormCoefficients,scalarFormCoefficients,← omegaIso_topIso]
  ext : 1
  simp

variable [T2Space M] [CompactSpace M]

/-- In top holomorphic degree the comparison of scalar forms is the one for
the canonical line, with constant one. -/
theorem scalarDolbeaultEquiv_top (q : ℕ)
    (v : Dolbeault.Dol (HolBundle.Line.trivial (coordinateAtlas E M e)).data n q) :
    moduleCohomologyMap q (HolomorphicForm.topIso M (coordinateBasis e)).hom
      (scalarDolbeaultEquiv E M e n q v) = canonicalDolbeaultEquiv E M e q v := by
  have h := moduleCohomologyMap_encodedEquiv E M e
    (Tangent.omegaEncoding (pure E M e) n (HolBundle.Line.trivial (coordinateAtlas E M e)))
    (HolomorphicForm.topIso M (coordinateBasis e)) (canonicalFormCoefficients E M e) q v
  rw [scalarFormCoefficients_top] at h
  exact h

end ComplexGeometry.ANNSComparison
