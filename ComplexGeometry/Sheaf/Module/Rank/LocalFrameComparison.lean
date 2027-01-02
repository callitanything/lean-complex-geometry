module
public import ComplexGeometry.Sheaf.Module.Rank.LocalFrameRank
import ComplexGeometry.Sheaf.Module.Coordinates.TupleReindex
import Oka.AnalyticFrames
import Mathlib.LinearAlgebra.Dimension.Finite
import ComplexGeometry.Sheaf.Module.Coordinates.TupleFiberRank
import ComplexGeometry.Sheaf.Module.Rank.FreeTupleCoherent
public import ComplexGeometry.Sheaf.Coherent.Basic
public import ComplexGeometry.Sheaf.Module.Local.ModuleFiber
public import ComplexGeometry.Sheaf.Module.Rank.LocalFrames
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import ComplexGeometry.Sheaf.Module.Local.FiniteModuleStalk
public import ComplexGeometry.Sheaf.Module.Tuple.TupleFiberBasis
import ComplexGeometry.Sheaf.Module.Tuple.TupleProjection

/-!
# Fixed-rank local frames and locally free data

A fixed-rank frame cover is equivalent to a locally free generator cover
whose generating sets are all equivalent to `Fin r`. The common rank may be
zero. On an empty space both conditions hold for every rank. A sheaf
isomorphism transports these conditions. On a finite-dimensional complex manifold,
frames of rank `r` exist exactly when the sheaf is locally free, of finite
type and has fiber dimension `r` at every point. The first two conditions
may use different covers. On a preconnected manifold it suffices to check
the dimension at one specified point. The implication from local frames to
coherence uses the Hausdorff condition through Oka's theorem.
Compactness is not required.
The model may lie in any universe. The base lies in `Type` for the module
sheaf and its cohomology.
-/

open ComplexGeometry CategoryTheory Opposite TopologicalSpace
open Oka.Transfer Oka.SiteSections Oka.Stein.Thickening Oka.Grauert.LocalRank
open scoped Topology ContDiff Manifold
public noncomputable section
namespace ComplexGeometry.HolomorphicModule
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X]
  {N : SheafOfModules.{0} (holomorphicStructureSheaf E X)} {r : ℕ}
  {U : Opens X} {I : Type}

private theorem isFreeTuple_cols_of_iso [Fintype I] (e : N.over U ≅
    SheafOfModules.free (R := (holomorphicStructureSheaf E X).over U) I) :
    IsFreeTuple (cols N U e.inv) := by
  have hf := frame_of_iso e
  refine ⟨hf.1, ?_⟩
  intro V h f hf' i
  exact congrFun (hf.2 h f hf') i

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
-- A finite subfamily is independent by projecting a relation onto each free coordinate.
private theorem independent_cols (φ : SheafOfModules.free
    (R := (holomorphicStructureSheaf E X).over U) I ⟶ N.over U) [IsIso φ] (K : Finset I) :
    Independent (fun i : K ↦ cols N U φ i.val) := by
  classical
  intro V h f hf i
  let T : Over U := Over.mk (homOfLE h)
  have ht := congrArg (fun z : Sec N V ↦ (inv φ).val.app (op T) z) hf
  change (inv φ).val.app (op T)
      (∑ j, (show Coeff (holomorphicStructureSheaf E X) V from f j) •
        rst N h (cols N U φ j.val)) = (inv φ).val.app (op T) 0 at ht
  change ((inv φ).val.app (op T)).hom
      (∑ j, (show Coeff (holomorphicStructureSheaf E X) V from f j) •
        rst N h (cols N U φ j.val)) = ((inv φ).val.app (op T)).hom 0 at ht
  rw [map_sum, map_zero] at ht
  simp only [map_smul] at ht
  have hb (j : K) :
      (inv φ).val.app (op T) (rst N h (cols N U φ j.val)) =
        freeBasisSection ((holomorphicStructureSheaf E X).over U) T j.val := by
    rw [cols_eq]
    have h := congrArg (fun k ↦ k.val.app (op T)
      (freeBasisSection ((holomorphicStructureSheaf E X).over U) T j.val)) (IsIso.hom_inv_id φ)
    exact h
  simp only [hb] at ht
  have hc := congrArg (freeCoordinate ((holomorphicStructureSheaf E X).over U) T i.val) ht
  simp only [map_sum, map_zero, map_smul, freeCoordinate_basis] at hc
  simpa using hc

/-- Local generators are free and each generating set is equivalent to `Fin r`. -/
@[expose] def HasLocallyFreeDataOfRank (N : SheafOfModules.{0} (holomorphicStructureSheaf E X)) (r : ℕ) : Prop :=
  ∃ q : N.LocalGeneratorsData.{0}, q.IsLocallyFreeData ∧
    ∀ i, Nonempty ((q.generators i).I ≃ Fin r)

/-- Fixed-rank frames give locally free generator data of that rank. -/
theorem HasLocalFrames.hasLocallyFreeDataOfRank (h : HasLocalFrames N r) :
    HasLocallyFreeDataOfRank N r := by
  classical
  choose U hU s hs using h
  let φ := fun x : X ↦ tupleMap (s x)
  have hi (x : X) : IsIso (φ x) := (hs x).isIso_tupleMap
  let G : N.LocalGeneratorsData.{0} := {
    I := X
    X := U
    coversTop := (Opens.coversTop_iff X U).mpr (by
      apply top_unique
      intro x hx
      exact Opens.mem_iSup.mpr ⟨x, hU x⟩)
    generators := fun x ↦ by
      letI : IsIso (φ x) := hi x
      exact (SheafOfModules.free.generatingSections
        (R := (holomorphicStructureSheaf E X).over (U x)) (Fin r)).ofEpi (φ x) }
  refine ⟨G, ?_, fun _ ↦ ⟨Equiv.refl (Fin r)⟩⟩
  constructor
  intro x
  let : IsIso (φ x) := hi x
  change IsIso ((SheafOfModules.free.generatingSections
    (R := (holomorphicStructureSheaf E X).over (U x)) (Fin r)).ofEpi (φ x)).π
  rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
  erw [Category.id_comp]
  exact hi x

/-- Locally free generator data of fixed rank give local frames. -/
theorem HasLocallyFreeDataOfRank.hasLocalFrames (h : HasLocallyFreeDataOfRank N r) :
    HasLocalFrames N r := by
  classical
  obtain ⟨q, hq, hr⟩ := h
  let : q.IsLocallyFreeData := hq
  intro x
  obtain ⟨i, hxi⟩ := ((Opens.coversTop_iff X q.X).mp q.coversTop).exists_mem x
  let e := (hr i).some
  let : Fintype (q.generators i).I := Fintype.ofEquiv (Fin r) e.symm
  let F := (asIso (q.generators i).π).symm
  have hs := isFreeTuple_cols_of_iso F
  exact ⟨q.X i, hxi, (cols N (q.X i) F.inv) ∘ e.symm, hs.reindex e.symm⟩

/-- Fixed-rank frames and fixed-rank locally free generator data are equivalent. -/
theorem hasLocalFrames_iff_locallyFreeDataOfRank :
    HasLocalFrames N r ↔ HasLocallyFreeDataOfRank N r :=
  ⟨HasLocalFrames.hasLocallyFreeDataOfRank, HasLocallyFreeDataOfRank.hasLocalFrames⟩

/-- An isomorphic sheaf has frames of the same rank. -/
theorem HasLocalFrames.of_iso {P : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
    (h : HasLocalFrames N r) (he : Nonempty (N ≅ P)) : HasLocalFrames P r := by
  obtain ⟨e⟩ := he
  intro x
  obtain ⟨U, hx, s, hs⟩ := h x
  let : IsIso (tupleMap s) := hs.isIso_tupleMap
  let F : N.over U ≅ SheafOfModules.free (R := (holomorphicStructureSheaf E X).over U) (Fin r) :=
    (asIso (tupleMap s)).symm
  let G : P.over U ≅ SheafOfModules.free (R := (holomorphicStructureSheaf E X).over U) (Fin r) :=
    ((SheafOfModules.overFunctor (holomorphicStructureSheaf E X) U).mapIso e).symm ≪≫ F
  exact ⟨U, hx, cols P U G.inv, isFreeTuple_cols_of_iso G⟩

/-- Isomorphic sheaves have frames of the same rank. -/
theorem hasLocalFrames_iff_of_iso {P : SheafOfModules.{0} (holomorphicStructureSheaf E X)}
    (he : Nonempty (N ≅ P)) : HasLocalFrames N r ↔ HasLocalFrames P r := by
  constructor
  · intro h
    exact h.of_iso he
  · intro h
    obtain ⟨e⟩ := he
    exact h.of_iso ⟨e.symm⟩

/-- A sheaf with finite local frames is of finite type. -/
theorem HasLocalFrames.isFiniteType (h : HasLocalFrames N r) : N.IsFiniteType := by
  apply Oka.Stein.Thickening.finite_of
  intro x
  obtain ⟨U, hx, s, hs⟩ := h x
  exact ⟨U, hx, Fin r, inferInstance, s, hs.1⟩

variable [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]

-- The finite subfamilies give independent germs in a finite stalk.
private theorem finite_index (φ : SheafOfModules.free
    (R := (holomorphicStructureSheaf E X).over U) I ⟶ N.over U) [IsIso φ] (p : X) (hp : p ∈ U) (hfinite : N.IsFiniteType) : Finite I := by
  let := finite_moduleStalk hfinite p
  have hi : LinearIndependent (holomorphicGerms E p) (fun i ↦ germMap N hp (cols N U φ i)) := by
    apply linearIndependent_iff_linearIndepOn_finset.mpr
    intro K
    exact (independent_cols φ K).linearIndependent_germs hp
  exact hi.finite

/-- A finite-type module has finite-dimensional fibers on a finite-dimensional complex manifold. -/
theorem finiteDimensional_moduleFiber_of_isFiniteType (h : N.IsFiniteType) (x : X) :
    FiniteDimensional ℂ (moduleFiber N x) := by
  let := finite_moduleStalk h x
  obtain ⟨n, v, hv⟩ := Module.Finite.exists_fin (R := holomorphicGerms E x) (M := moduleStalk N x)
  have hw : Submodule.span ℂ (Set.range (fun j ↦ moduleFiberMap N x (v j))) = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨z, rfl⟩ := (moduleFiberKernel N x).mkQ_surjective y
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun (holomorphicGerms E x)).mp
      (show z ∈ Submodule.span (holomorphicGerms E x) (Set.range v) by rw [hv]; trivial)
    apply (Submodule.mem_span_range_iff_exists_fun ℂ).mpr
    refine ⟨fun j ↦ holomorphicGerms.value (a j), ?_⟩
    simpa only [map_sum, moduleFiberMap_smul] using congrArg (moduleFiberMap N x) ha
  apply Module.Finite.of_fg_top
  rw [← hw]
  exact Submodule.fg_span (Set.finite_range _)

/-- Finite frames and a common fiber dimension give frames of that rank. -/
private theorem hasLocalFrames_of_freeTuples_of_finrank
    (hc : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ (I : Type) (_ : Fintype I)
      (s : I → onOpen N U), IsFreeTuple s)
    (hr : ∀ x, Module.finrank ℂ (moduleFiber N x) = r) : HasLocalFrames N r := by
  intro x
  obtain ⟨U, hx, I, hI, s, hs⟩ := hc x
  let : Fintype I := hI
  have hc' : Fintype.card I = r := (hs.finrank_moduleFiber hx).symm.trans (hr x)
  obtain ⟨t, ht⟩ := hs.exists_fin hc'
  exact ⟨U, hx, t, ht⟩

/-- On a preconnected space one fiber dimension determines the rank of finite frames. -/
private theorem hasLocalFrames_of_freeTuples_of_finrank_at [PreconnectedSpace X]
    (hc : ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ (I : Type) (_ : Fintype I)
      (s : I → onOpen N U), IsFreeTuple s)
    (x : X) (hr : Module.finrank ℂ (moduleFiber N x) = r) : HasLocalFrames N r := by
  apply hasLocalFrames_of_freeTuples_of_finrank hc
  intro y
  have h := (isLocallyConstant_finrank_moduleFiber hc).apply_eq_of_preconnectedSpace y x
  exact h.trans hr

/-- Finite type and local freeness give finite local frames, with varying ranks. -/
private theorem freeTuples_of_isFiniteType_of_isLocallyFree (hf : N.IsFiniteType) (hl : N.IsLocallyFree) :
    ∀ x : X, ∃ U : Opens X, x ∈ U ∧ ∃ (I : Type) (_ : Fintype I)
      (s : I → onOpen N U), IsFreeTuple s := by
  classical
  obtain ⟨q, hq⟩ := hl.exists_isLocallyFreeData
  let : q.IsLocallyFreeData := hq
  intro x
  obtain ⟨i, hi⟩ := ((Opens.coversTop_iff X q.X).mp q.coversTop).exists_mem x
  let φ := (q.generators i).π
  let : IsIso φ := inferInstance
  let : Finite (q.generators i).I := finite_index φ x hi hf
  let : Fintype (q.generators i).I := Fintype.ofFinite _
  let F := (asIso φ).symm
  exact ⟨q.X i, hi, (q.generators i).I, inferInstance,
    cols N (q.X i) F.inv, isFreeTuple_cols_of_iso F⟩

/-- The fiber dimension of a finite-type locally free module is locally constant. -/
theorem isLocallyConstant_finrank_moduleFiber_of_isLocallyFree_of_isFiniteType
    (hl : N.IsLocallyFree) (hf : N.IsFiniteType) :
    IsLocallyConstant (fun x : X ↦ Module.finrank ℂ (moduleFiber N x)) :=
  isLocallyConstant_finrank_moduleFiber (freeTuples_of_isFiniteType_of_isLocallyFree hf hl)

/-- Fixed-rank frames are exactly finite-type locally free modules of that fiber dimension. -/
theorem hasLocalFrames_iff_locallyFree_finiteType_finrank :
    HasLocalFrames N r ↔ N.IsLocallyFree ∧ N.IsFiniteType ∧
      ∀ x : X, Module.finrank ℂ (moduleFiber N x) = r := by
  constructor
  · intro h
    exact ⟨h.isLocallyFree, h.isFiniteType, h.finrank_moduleFiber⟩
  · rintro ⟨hl, hf, hr⟩
    exact hasLocalFrames_of_freeTuples_of_finrank (freeTuples_of_isFiniteType_of_isLocallyFree hf hl) hr

/-- On a preconnected space, one fiber determines the rank of a finite-type locally free module. -/
theorem hasLocalFrames_iff_locallyFree_finiteType_finrank_at [PreconnectedSpace X] (x : X) :
    HasLocalFrames N r ↔ N.IsLocallyFree ∧ N.IsFiniteType ∧
      Module.finrank ℂ (moduleFiber N x) = r := by
  constructor
  · intro h
    exact ⟨h.isLocallyFree, h.isFiniteType, h.finrank_moduleFiber x⟩
  · rintro ⟨hl, hf, hr⟩
    exact hasLocalFrames_of_freeTuples_of_finrank_at
      (freeTuples_of_isFiniteType_of_isLocallyFree hf hl) x hr

/-- A finite-type locally free module has frames of its common fiber dimension. -/
theorem hasLocalFrames_of_isLocallyFree_of_isFiniteType_of_finrank
    (hl : N.IsLocallyFree) (hf : N.IsFiniteType)
    (hr : ∀ x : X, Module.finrank ℂ (moduleFiber N x) = r) : HasLocalFrames N r :=
  hasLocalFrames_iff_locallyFree_finiteType_finrank.mpr ⟨hl, hf, hr⟩

/-- At a chosen point, the fiber dimension is the rank of frames on a preconnected space. -/
theorem hasLocalFrames_of_isLocallyFree_of_isFiniteType_at [PreconnectedSpace X]
    (hl : N.IsLocallyFree) (hf : N.IsFiniteType) (x : X) :
    HasLocalFrames N (Module.finrank ℂ (moduleFiber N x)) :=
  (hasLocalFrames_iff_locallyFree_finiteType_finrank_at x).mpr ⟨hl, hf, rfl⟩

/-- On a Hausdorff complex manifold of finite dimension, finite frames give coherence. -/
theorem HasLocalFrames.isCoherent_of_manifold [T2Space X] (h : HasLocalFrames N r) : IsCoherent N :=
  h.isCoherent (isCoherent_structureSheaf E X)

end ComplexGeometry.HolomorphicModule
