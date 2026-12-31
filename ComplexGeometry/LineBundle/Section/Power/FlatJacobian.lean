module
public import ComplexGeometry.LineBundle.Canonical.DifferentialWedge
public import ComplexGeometry.LineBundle.Canonical.CanonicalOpenEquiv
public import ComplexGeometry.LineBundle.Tensor.Local
public import ComplexGeometry.LineBundle.Section.Power.IntegralFlatFrames
public import ComplexGeometry.LineBundle.Section.Compact
public import ComplexGeometry.Manifold.OneForm.Holomorphic.PeriodInverse

/-! # The global differential wedge in flat frames -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold Module
open scoped ContDiff Manifold Topology
open CategoryTheory Opposite ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.TopologicalComparison ANNS.AlgebraicTopology
namespace ComplexGeometry.LineCocycle.IntegralFlatFrames

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ,E) ∞ X] {ι κ : Type*}
  {L : LineCocycle E X ι} {K : LineCocycle E X κ}
  {U : X → Opens X} {z : A (GX (TopCat.of X) ℤ) U 1} {m : ℕ}
  (D : IntegralFlatFrames L U z m) (Q : IntegralFlatFrames K U z m)
  (hcover : D.cover = Q.cover) (k : Basis (Fin 2) ℂ E)
  (s : L.sections) (t : K.sections)

/-- The wedge of local coefficient differentials, multiplied by both frames. -/
def localWedge (i : X) : ((canonicalLine E X).tensor (L.tensor K)).sectionsOn (D.cover i) := by
  let Q' := Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem
  let u : HolomorphicFunction E (D.cover i) := ⟨D.coefficient s i,D.coefficient_contMDiff s i⟩
  let v : HolomorphicFunction E (D.cover i) := ⟨Q'.coefficient t i,Q'.coefficient_contMDiff t i⟩
  let w : (canonicalLine E X).sectionsOn (D.cover i) :=
    (canonicalOpenEquiv E (D.cover i)).symm (differentialWedge k u v)
  have hframe : (fun x : D.cover i ↦ (D.frame i).val x * (Q'.frame i).val x) ∈
      (L.tensor K).sectionsOn (D.cover i) := by
    change _ ∈ ((L.tensor K).pullback (contMDiff_subtypeVal (U := D.cover i))).sections
    rw [pullback_tensor]
    exact ((L.restrict (D.cover i)).tensorSections (K.restrict (D.cover i)) (D.frame i) (Q'.frame i)).property
  let h : (L.tensor K).sectionsOn (D.cover i) := ⟨_,hframe⟩
  refine ⟨fun x ↦ w.val x * h.val x, ?_⟩
  change _ ∈ (((canonicalLine E X).tensor (L.tensor K)).pullback
    (contMDiff_subtypeVal (U := D.cover i))).sections
  rw [pullback_tensor]
  exact (((canonicalLine E X).restrict (D.cover i)).tensorSections ((L.tensor K).restrict (D.cover i)) w h).property

/-- The local expression in the preferred frames. -/
theorem localWedge_apply (i : X) (x : D.cover i) :
    (localWedge D Q hcover k s t i).val x =
      planeWedge k (modelDifferential E ℂ (D.coefficient s i) x)
        (modelDifferential E ℂ ((Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem).coefficient t i) x) *
        ((D.frame i).val x * ((Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem).frame i).val x) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The local sections coincide on overlaps because both frame changes are locally constant. -/
theorem localWedge_compatible (i j : X) :
    ((canonicalLine E X).tensor (L.tensor K)).restrictSections inf_le_left (localWedge D Q hcover k s t i) =
      ((canonicalLine E X).tensor (L.tensor K)).restrictSections inf_le_right (localWedge D Q hcover k s t j) := by
  let Q' := Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem
  let R : Opens X := D.cover i ⊓ D.cover j
  let li : R → D.cover i := Opens.inclusion inf_le_left
  let lj : R → D.cover j := Opens.inclusion inf_le_right
  let fi : HolomorphicFunction E (D.cover i) := ⟨D.coefficient s i,D.coefficient_contMDiff s i⟩
  let fj : HolomorphicFunction E (D.cover j) := ⟨D.coefficient s j,D.coefficient_contMDiff s j⟩
  let gi : HolomorphicFunction E (D.cover i) := ⟨Q'.coefficient t i,Q'.coefficient_contMDiff t i⟩
  let gj : HolomorphicFunction E (D.cover j) := ⟨Q'.coefficient t j,Q'.coefficient_contMDiff t j⟩
  apply Subtype.ext
  funext x
  change (localWedge D Q hcover k s t i).val (li x) = (localWedge D Q hcover k s t j).val (lj x)
  rw [localWedge_apply,localWedge_apply]
  have he₁ : (fj ∘ lj) =ᶠ[𝓝 x] (fun y ↦ frameTransition L D.frame i j x * (fi ∘ li) y) := by
    filter_upwards [(D.locally_constant i j).eventually_eq x] with y hy
    change D.coefficient s j (lj y) = frameTransition L D.frame i j x * D.coefficient s i (li y)
    rw [D.coefficient_change s i j y,hy]
  have he₂ : (gj ∘ lj) =ᶠ[𝓝 x] (fun y ↦ frameTransition K Q'.frame i j x * (gi ∘ li) y) := by
    filter_upwards [(Q'.locally_constant i j).eventually_eq x] with y hy
    change Q'.coefficient t j (lj y) = frameTransition K Q'.frame i j x * Q'.coefficient t i (li y)
    rw [Q'.coefficient_change t i j y,hy]
  have hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (fi ∘ li) x :=
    (fi.contMDiff (li x)).comp x (contMDiff_inclusion inf_le_left x)
  have hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ (gi ∘ li) x :=
    (gi.contMDiff (li x)).comp x (contMDiff_inclusion inf_le_left x)
  have hw := planeWedge_of_eventually_eq_const_mul k hf hg
    (frameTransition L D.frame i j x) (frameTransition K Q'.frame i j x) he₁ he₂
  rw [modelDifferential_inclusion_comp inf_le_right fj x,
    modelDifferential_inclusion_comp inf_le_right gj x,
    modelDifferential_inclusion_comp inf_le_left fi x,
    modelDifferential_inclusion_comp inf_le_left gi x] at hw
  change planeWedge k (modelDifferential E ℂ (D.coefficient s j) (lj x))
      (modelDifferential E ℂ (Q'.coefficient t j) (lj x)) = _ at hw
  rw [hw,frameTransition_apply,frameTransition_apply]
  have hD := D.frame_ne_zero j (lj x)
  have hQ := Q'.frame_ne_zero j (lj x)
  change planeWedge k (modelDifferential E ℂ fi (li x)) (modelDifferential E ℂ gi (li x)) *
      ((D.frame i).val (li x) * (Q'.frame i).val (li x)) =
    (((D.frame i).val (li x) / (D.frame j).val (lj x)) *
      ((Q'.frame i).val (li x) / (Q'.frame j).val (lj x)) *
      planeWedge k (modelDifferential E ℂ fi (li x)) (modelDifferential E ℂ gi (li x))) *
        ((D.frame j).val (lj x) * (Q'.frame j).val (lj x))
  field_simp

/-- Scalar values of the local sections agree at every common point. -/
theorem localWedge_value_eq (i j : X) (x : (D.cover i ⊓ D.cover j : Opens X)) :
    (localWedge D Q hcover k s t i).val (Opens.inclusion inf_le_left x) =
      (localWedge D Q hcover k s t j).val (Opens.inclusion inf_le_right x) := by
  exact congrFun (congrArg Subtype.val (localWedge_compatible D Q hcover k s t i j)) x

/-- The local differential wedges glue to a section of the canonical bundle
with both coefficient lines. -/
def globalWedge : ((canonicalLine E X).tensor (L.tensor K)).sections := ⟨
  fun x ↦ (localWedge D Q hcover k s t x).val ⟨x,D.mem x⟩, by
    apply ((canonicalLine E X).tensor (L.tensor K)).mem_sections_of_locally
    intro x
    refine ⟨D.cover x,D.mem x,?_⟩
    have he : (fun y : D.cover x ↦ (localWedge D Q hcover k s t y.val).val ⟨y.val,D.mem y.val⟩) =
        (localWedge D Q hcover k s t x).val := by
      funext y
      exact (localWedge_value_eq D Q hcover k s t x y.val ⟨y.val,y.property,D.mem y.val⟩).symm
    change (fun y : D.cover x ↦ (localWedge D Q hcover k s t y.val).val ⟨y.val,D.mem y.val⟩) ∈ _
    rw [he]
    exact (localWedge D Q hcover k s t x).property⟩

/-- The global wedge has the prescribed local expression in every frame. -/
theorem globalWedge_apply (i : X) (x : D.cover i) :
    (globalWedge D Q hcover k s t).val x.val = (localWedge D Q hcover k s t i).val x := by
  change (localWedge D Q hcover k s t x.val).val ⟨x.val,D.mem x.val⟩ = _
  exact (localWedge_value_eq D Q hcover k s t i x.val ⟨x.val,x.property,D.mem x.val⟩).symm

/-- The two local coefficient functions form a map to `ℂ²`. -/
def localCoordinates (i : X) (x : D.cover i) : Fin 2 → ℂ :=
  ![D.coefficient s i x,
    (Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem).coefficient t i x]

/-- A nonzero differential wedge makes the local coefficient map a local biholomorphism. -/
theorem localCoordinates_isLocalDiffeomorphAt (i : X) (x : D.cover i)
    (h : (globalWedge D Q hcover k s t).val x.val ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ, Fin 2 → ℂ) ∞ (localCoordinates D Q hcover s t i) x := by
  have hw : planeWedge k (modelDifferential E ℂ (D.coefficient s i) x)
      (modelDifferential E ℂ ((Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem).coefficient t i) x) ≠ 0 := by
    intro hz
    apply h
    rw [globalWedge_apply,localWedge_apply,hz,zero_mul]
  apply isLocalDiffeomorphAt_of_planeWedge k
  · filter_upwards [] with y j
    fin_cases j
    · exact D.coefficient_contMDiff s i y
    · exact (Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem).coefficient_contMDiff t i y
  · change planeWedge k (modelDifferential E ℂ (D.coefficient s i) x)
      (modelDifferential E ℂ ((Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem).coefficient t i) x) ≠ 0
    exact hw

/-- On a compact preconnected manifold, a nonzero wedge section of a trivial
canonical tensor product is nowhere zero. -/
theorem globalWedge_ne_zero_everywhere [CompactSpace X] [PreconnectedSpace X]
    (htriv : ((canonicalLine E X).tensor (L.tensor K)).IsTrivial)
    (x : X) (hx : (globalWedge D Q hcover k s t).val x ≠ 0) :
    ∀ y, (globalWedge D Q hcover k s t).val y ≠ 0 := by
  have htor : ((canonicalLine E X).tensor (L.tensor K)).IsTorsion :=
    ⟨1,by decide,LineCocycle.isTrivial_power htriv 1⟩
  apply htor.nowhere_zero
  intro hzero
  have hz := congrFun (congrArg Subtype.val hzero) x
  exact hx hz

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X] in
/-- The local coordinates avoid the origin if the two sections have no common zero. -/
theorem localCoordinates_ne_zero (i : X) (x : D.cover i)
    (h : ∀ y, s.val y ≠ 0 ∨ t.val y ≠ 0) : localCoordinates D Q hcover s t i x ≠ 0 := by
  intro hz
  have h₁ := congrFun hz 0
  have h₂ := congrFun hz 1
  have hs : s.val x.val = 0 := by
    apply (D.coefficient_eq_zero_iff s i x).mp
    simpa [localCoordinates] using h₁
  have ht : t.val x.val = 0 := by
    apply ((Q.refine D.cover (fun i ↦ le_of_eq (congrFun hcover i)) D.mem).coefficient_eq_zero_iff t i x).mp
    simpa [localCoordinates] using h₂
  exact (h x.val).elim (fun hh ↦ hh hs) (fun hh ↦ hh ht)

/-- Under triviality, one nonzero value of the global wedge makes every local
coefficient map a local biholomorphism. -/
theorem localCoordinates_isLocalDiffeomorph [CompactSpace X] [PreconnectedSpace X]
    (htriv : ((canonicalLine E X).tensor (L.tensor K)).IsTrivial)
    (x : X) (hx : (globalWedge D Q hcover k s t).val x ≠ 0) (i : X) :
    IsLocalDiffeomorph 𝓘(ℂ,E) 𝓘(ℂ, Fin 2 → ℂ) ∞ (localCoordinates D Q hcover s t i) := by
  intro y
  apply localCoordinates_isLocalDiffeomorphAt
  exact globalWedge_ne_zero_everywhere D Q hcover k s t htriv x hx y.val

end ComplexGeometry.LineCocycle.IntegralFlatFrames
