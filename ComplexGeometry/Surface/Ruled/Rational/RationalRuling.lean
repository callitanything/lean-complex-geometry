module

import ComplexGeometry.Surface.ProjectivePlane.RationalNet
import ComplexGeometry.Surface.Ruled.Rational.RulingNet
import ComplexGeometry.Surface.Classification.Table.NegativeBetti
import ComplexGeometry.Surface.Classification.Table.RulingDimension
import ComplexGeometry.LineBundle.Cohomology.SerreDuality
import ComplexGeometry.Topology.Excision.ProperCollapse
public import ComplexGeometry.Surface.Classification.Table.Negative
import ComplexGeometry.Fibration.Connected.GeneralFibers

/-!
# Rationality for a ruling with base of genus zero
-/

public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open Module LineCocycle

open scoped RiemannSphere

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
variable {B : Type} [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : X → B}

omit [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [T2Space X] [ConnectedSpace X]
  [IsManifold 𝓘(ℂ) ∞ B] in
private theorem sphereBundle_isClosedMap (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) :
    IsClosedMap p := by
  -- Compactness of the fiber makes the projection closed in each local product.
  intro S hS
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro b hb
  obtain ⟨U,hU,hbU,φ,hsource,htarget,hproj⟩ := h.2.2 b
  let V := φ.target ∩ φ.symm ⁻¹' Sᶜ
  have hV : IsOpen V := φ.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage
    φ.open_target hS.isOpen_compl
  let W : Set B := (Prod.fst '' Vᶜ)ᶜ
  have hW : IsOpen W := (isClosedMap_fst_of_compactSpace _ hV.isClosed_compl).isOpen_compl
  have hbW : b ∈ W := by
    intro hbad
    obtain ⟨⟨b',v⟩,hv,hb'⟩ := hbad
    change b' = b at hb'
    subst b'
    have ht : (b,v) ∈ φ.target := by rw [htarget]; exact ⟨hbU,mem_univ _⟩
    have hs : φ.symm (b,v) ∈ Sᶜ := by
      intro hxS
      have hpx := hproj (φ.symm (b,v)) (φ.map_target ht)
      have he : p (φ.symm (b,v)) = b := hpx.symm.trans (congrArg Prod.fst (φ.right_inv ht))
      exact hb ⟨φ.symm (b,v),hxS,he⟩
    exact hv ⟨ht,hs⟩
  refine Filter.mem_of_superset ((hU.inter hW).mem_nhds ⟨hbU,hbW⟩) ?_
  rintro z ⟨hzU,hzW⟩ ⟨x,hxS,hxz⟩
  have hx : x ∈ φ.source := by
    rw [hsource]
    change p x ∈ U
    rw [hxz]
    exact hzU
  have hv : φ x ∈ Vᶜ := by
    rintro ⟨_,hs⟩
    apply hs
    exact (show φ.symm (φ x) = x from φ.left_inv hx).symm ▸ hxS
  apply hzW
  exact ⟨φ x,hv,(hproj x hx).trans hxz⟩

omit [IsManifold 𝓘(ℂ,E) ∞ X] [ConnectedSpace X] [IsManifold 𝓘(ℂ) ∞ B] in
private theorem sphereBundle_baseT2
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) : T2Space B := by
  let : T1Space B := ChartedSpace.t1Space ℂ B
  have hp : IsProperMap p := isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨h.1.continuous, sphereBundle_isClosedMap h, fun b ↦
      (isClosed_singleton.preimage h.1.continuous).isCompact⟩
  exact t2Space_of_proper_surjective hp h.2.1

omit [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℂ) ∞ B] in
private theorem sphereBundle_model_dimension
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) : finrank ℂ E = 2 := by
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨U,hU,hxU,φ,hsource,htarget,hproj⟩ := h.2.2 (p x)
  have hx : x ∈ φ.source := by rw [hsource]; exact hxU
  let L : E ≃L[ℂ] ℂ × ℂ :=
    (φ.isLocalDiffeomorphAt _ _ _ hx).mfderivToContinuousLinearEquiv (by simp)
  simpa using L.toLinearEquiv.finrank_eq

/-- A holomorphic sphere bundle over a curve of genus zero is a rational surface when
its total space is compact, connected, and Hausdorff. The model, surface, and base are in `Type`
as in the rational-surface classification. -/
theorem IsHolomorphicFiberBundle.isRationalSurface_of_genus_zero
    (h : IsHolomorphicFiberBundle E ℂ ℂ RiemannSphere p) (hg : curveGenus B = 0) :
    IsRationalSurface E X := by
  have d : finrank ℂ E = 2 := sphereBundle_model_dimension h
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ d
  let : T2Space B := sphereBundle_baseT2 h
  let : CompactSpace B := h.2.1.compactSpace h.1.continuous
  let : ConnectedSpace B := h.2.1.connectedSpace h.1.continuous
  let : Infinite B := infinite_curve B
  have ha : algebraicDimension E X = 2 := h.algebraicDimension_eq_two_of_sphere d
  have hne : ¬ ∃ J : LineCocycle E X X, finrank ℂ (J.homLine (canonicalLine E X)).sections <
      finrank ℂ (J.cohomology 2) := by
    rintro ⟨J,hJ⟩
    have hj : finrank ℂ (J.cohomology 2) =
        finrank ℂ (J.homLine (canonicalLine E X)).sections := by
      rw [← d]
      exact J.finrank_top_cohomology
    exact (lt_irrefl _) (hJ.trans_eq hj)
  obtain ⟨Z,t,c,a,k,u,v,π,hπ,μ,H,hu,b,hb⟩ :=
    h.exists_triple_of_genus_zero d ha hg hne
  exact isRationalSurface_of_triple_on_modification d hπ hu b hb

omit [IsManifold 𝓘(ℂ,E) ∞ X] [CompactSpace X] [T2Space X] [ConnectedSpace X] in
/-- A ruled compact complex surface is rational precisely when its base curve has genus zero.
The model and surface are in `Type` as in the rational-surface classification. -/
theorem IsRuledSurface.isRationalSurface_iff_genus_zero {g : ℕ}
    (h : IsRuledSurface E X g) : IsRationalSurface E X ↔ g = 0 := by
  let : FiniteDimensional ℂ E := Module.finite_of_finrank_eq_succ h.1.dimension
  let : IsManifold 𝓘(ℂ,E) ∞ X := h.1.manifold
  let : CompactSpace X := h.1.compact
  let : T2Space X := h.1.hausdorff
  let : ConnectedSpace X := h.1.connected
  constructor
  · intro hr
    by_contra hn
    have hb := h.one_lt_firstBettiNumber (Nat.pos_of_ne_zero hn)
    rw [hr.firstBettiNumber_eq_zero] at hb
    exact (not_lt_of_ge (le_of_lt zero_lt_one)) hb
  intro hg
  obtain ⟨hd,B',t,c,i,u,k,v,n,q,hq,hb⟩ := h
  exact hb.isRationalSurface_of_genus_zero (hq.trans hg)

end ComplexGeometry
