module

public import ComplexGeometry.LineBundle.Root.Lift
public import ComplexGeometry.LineBundle.Root.Action
public import ComplexGeometry.LineBundle.Tensor.Local

/-!
# Change of base for the roots of a line bundle

Use the holomorphic root construction on the source as the ordinary
topological fiber product. The new projection to the original root
space is holomorphic even if the model dimensions differ.
-/

@[expose] public noncomputable section

open Bundle Function Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace ComplexGeometry.LineCocycle.Root

variable {E M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M]
  {L : LineCocycle E M ι} {n : ℕ}
  {s : (L.power n).sections} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

variable {F X : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [TopologicalSpace X] [ChartedSpace F X] {f : X → M}
  (hf : ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ f)

/-- The frame of the corresponding power on the source. -/
abbrev pullbackFrame (s : (L.power n).sections) : ((L.pullback hf).power n).sections :=
  ⟨fun x ↦ s.val (f x), ((L.power n).pullbackSections hf s).property⟩

/-- The natural map to the root space over the original base. -/
def fromPullback (r : ((L.pullback hf).Root (pullbackFrame hf s) hn (fun x ↦ hs (f x)))) : L.Root s hn hs :=
  ⟨f r.base, r.value, r.equation⟩

@[simp]
theorem base_fromPullback (r : ((L.pullback hf).Root (pullbackFrame hf s) hn (fun x ↦ hs (f x)))) :
    (fromPullback hf r).base = f r.base := by
  rfl

@[simp]
theorem value_fromPullback (r : ((L.pullback hf).Root (pullbackFrame hf s) hn (fun x ↦ hs (f x)))) :
    (fromPullback hf r).value = r.value := by
  rfl

theorem fromPullback_smul (ζ : rootsOfUnity n ℂ)
    (r : ((L.pullback hf).Root (pullbackFrame hf s) hn (fun x ↦ hs (f x)))) : fromPullback hf (ζ • r) = ζ • fromPullback hf r := by
  rfl

theorem coord_fromPullback (i : ι) (r : ((L.pullback hf).Root (pullbackFrame hf s) hn (fun x ↦ hs (f x)))) :
    coord i (fromPullback hf r) = coord i r := by
  rfl

theorem continuous_fromPullback :
    Continuous (fromPullback (s := s) (hn := hn) (hs := hs) hf) := by
  apply continuous_iff_continuousAt.mpr
  intro r
  apply (continuousAt_iff (i := L.indexAt (f r.base)) (L.mem_domain (f r.base))).mpr
  exact ⟨hf.continuous.continuousAt.comp continuous_base.continuousAt,
    (continuousAt_coord (L.mem_domain (f r.base)) (r := r))⟩

/-- The pullback square is cartesian for the intrinsic topologies. -/
def pullbackHomeomorph :
    ((L.pullback hf).Root (pullbackFrame hf s) hn (fun x ↦ hs (f x))) ≃ₜ
      {u : X × L.Root s hn hs // f u.1 = u.2.base} where
  toFun r := ⟨(r.base, fromPullback hf r), rfl⟩
  invFun u := ⟨u.val.1, u.val.2.value, by
    exact u.val.2.equation.trans (congrArg s.val u.property.symm)
  ⟩
  left_inv := by
    intro r
    cases r
    rfl
  right_inv := by
    intro u
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Root.ext
      · exact u.property
      · rfl
  continuous_toFun := by
    exact (continuous_base.prodMk (continuous_fromPullback hf)).subtype_mk _
  continuous_invFun := by
    apply continuous_iff_continuousAt.mpr
    intro u
    have hu : f u.val.1 ∈ L.domain (L.indexAt u.val.2.base) := by
      rw [u.property]
      exact L.mem_domain _
    apply (continuousAt_iff (i := L.indexAt u.val.2.base) hu).mpr
    refine ⟨(continuous_fst.comp continuous_subtypeVal).continuousAt, ?_⟩
    have hp : Continuous (fun v : {u : X × L.Root s hn hs // f u.1 = u.2.base} ↦ v.val.2) :=
      continuous_snd.comp continuous_subtypeVal
    have hc := ContinuousAt.comp (f := fun v : {u : X × L.Root s hn hs // f u.1 = u.2.base} ↦ v.val.2)
      (x := u) (continuousAt_coord (r := u.val.2) (L.mem_domain u.val.2.base))
      (hp.continuousAt (x := u))
    apply hc.congr_of_eventuallyEq
    filter_upwards [] with v
    simp only [Function.comp_apply, coord, LineCocycle.pullback]
    rw [v.property]

theorem range_fromPullback :
    Set.range (fromPullback (s := s) (hn := hn) (hs := hs) hf) = base ⁻¹' Set.range f := by
  ext r
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x.base, rfl⟩
  · rintro ⟨x, hx⟩
    refine ⟨⟨x, r.value, ?_⟩, ?_⟩
    · exact r.equation.trans (congrArg s.val hx.symm)
    · apply Root.ext
      · exact hx
      · rfl

theorem isEmbedding_fromPullback (he : Topology.IsEmbedding f) :
    Topology.IsEmbedding (fromPullback (s := s) (hn := hn) (hs := hs) hf) := by
  have hpair := ((he.prodMap (Topology.IsEmbedding.id)).comp
    (Topology.IsEmbedding.subtypeVal.comp (pullbackHomeomorph (L := L) (s := s) (hn := hn) (hs := hs) hf).isEmbedding))
  have hc : Continuous (fun r : L.Root s hn hs ↦ (r.base, r)) :=
    continuous_base.prodMk continuous_id
  apply Topology.IsEmbedding.of_comp (continuous_fromPullback hf) hc
  convert hpair using 1
  funext r
  rfl

variable [IsManifold 𝓘(ℂ, E) ∞ M] [IsManifold 𝓘(ℂ, F) ∞ X]

theorem contMDiff_fromPullback :
    ContMDiff 𝓘(ℂ, F) 𝓘(ℂ, E) ∞ (fromPullback (s := s) (hn := hn) (hs := hs) hf) := by
  apply contMDiff_of_continuous_lift isLocalDiffeomorph_base
    (hf.comp isLocalDiffeomorph_base.contMDiff) (continuous_fromPullback hf)
  rfl

end ComplexGeometry.LineCocycle.Root
