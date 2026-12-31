module

public import AtiyahSinger.Topology.ComplexThomCharacter
public import ComplexGeometryHRR.CharacterLow
public import ComplexGeometryHRR.EulerPullback

@[expose] public section

/-!
# The top Chern class is the Euler class

For a complex bundle of rank `r` the rational Chern class of weight `r` is the Euler class of
the underlying real bundle with its complex orientation. On the flag bundle both are the
product of the Chern roots, and pullback to the flag bundle is injective.
-/

noncomputable section
namespace IndexInterop

open AtiyahSinger AtiyahSinger.ComplexBundle Bundle CategoryTheory

/-- The elementary symmetric polynomial of top degree is the product. -/
theorem esymm_top {R : Type*} [CommSemiring R] {r : ℕ} (a : Fin r → R) :
    (Finset.univ.val.map a).esymm r = ∏ i, a i := by
  have hc : Multiset.card (Finset.univ.val.map a) = r := by simp
  have h := Multiset.powersetCard_self (Finset.univ.val.map a)
  rw [hc] at h
  rw [Multiset.esymm, h, Multiset.map_singleton, Multiset.sum_singleton]
  rfl

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] (E : X → Type)
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace Unit E)] [IsFiniteRank E]
  (h : ContinuousHermitianMetric E) (r : ℕ) (hr : ∀ x, Module.finrank ℂ (E x) = r)

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- On a compact Hausdorff space the top Chern class of a complex bundle of constant rank is its
Euler class. In rank zero both are one. -/
theorem evenChern_top : evenChern E h r =
    singularEvenCohomologyOf ℚ X r (h.complexCohomologyEulerClass r hr) := by
  classical
  let : ∀ x, NormedAddCommGroup (E x) := h.fiberNormedAddCommGroup
  let : ∀ x, InnerProductSpace ℂ (E x) := h.fiberInnerProductSpace
  let V := EuclideanSpace ℂ (Fin r)
  let := nativeModelTopology E V
  let := h.nativeFiberBundle r hr
  let := h.nativeVectorBundle r hr
  let hN := h.nativeModelMetric r
  let := hermitianFlagTopology r E hN
  let Q := HermitianFlagBundle r E hN
  let p := hermitianFlagProjection r E hN
  let : CompactSpace Q := by
    constructor
    simpa only [Set.preimage_univ] using
      (hermitianFlagProjection_isProperMap r E hN).isCompact_preimage isCompact_univ
  let : T2Space Q := t2Space_hermitianFlagBundle r E hN
  let L := HermitianFlagLine r E hN
  let : ∀ i, TopologicalSpace (TotalSpace Unit (L i)) :=
    fun i ↦ hermitianFlagLineTopology r E hN i
  let : ∀ i, IsFiniteRank (L i) := fun i ↦ isFiniteRank_hermitianFlagLine r E hN i
  let := finiteSumTopology r L
  let hL (i : Fin r) : ContinuousHermitianMetric (L i) :=
    (nonempty_continuousHermitianMetric (L i)).some
  have hline (i : Fin r) (q : Q) : Module.finrank ℂ (L i q) = 1 := q.2.property.2.1 i
  let P := (p : Q → X) *ᵖ E
  let := isFiniteRank_pullback (E := E) p
  let hP := h.pullback p
  have hPdim (q : Q) : Module.finrank ℂ (P q) = r := hr (p q)
  have ht := ContinuousHermitianMetric.modelTopology_nativeModelTopology (E := E) r
  dsimp only at ht
  let originalTopology : TopologicalSpace (TotalSpace Unit E) := inferInstance
  let := modelTopology V E
  let nativeSplit := hermitianFlagSplitting r E hN
  let splitLinear (q : Q) : P q ≃ₗ[ℂ] FiniteSum r L q := (nativeSplit.linearEquiv q).symm
  have hforward : Continuous (fun z : TotalSpace Unit P ↦
      (⟨z.proj, splitLinear z.proj z.snd⟩ : TotalSpace Unit (FiniteSum r L))) :=
    nativeSplit.continuous_symm
  have hbackward : Continuous (fun z : TotalSpace Unit (FiniteSum r L) ↦
      (⟨z.proj, (splitLinear z.proj).symm z.snd⟩ : TotalSpace Unit P)) :=
    nativeSplit.continuous_total
  let := originalTopology
  have hpullback :
      @Pullback.TotalSpace.topologicalSpace _ Unit E _ p inferInstance (modelTopology V E) =
        @Pullback.TotalSpace.topologicalSpace _ Unit E _ p inferInstance inferInstance :=
    congrArg (fun t ↦ @Pullback.TotalSpace.topologicalSpace _ Unit E _ p inferInstance t) ht
  let e : AtiyahSinger.ComplexBundle.Iso P (FiniteSum r L) :=
    { linearEquiv := splitLinear
      continuous_total := by
        rw [hpullback] at hforward
        exact hforward
      continuous_symm := by
        rw [hpullback] at hbackward
        exact hbackward }
  rw [(evenClasses_eq_model E h r hr).1]
  apply flagPullback_injective r E hN
  rw [pullback_evenChern, singularEvenCohomologyPullback_of]
  refine Eq.trans ?_ (congrArg (singularEvenCohomologyOf ℚ Q r)
    (complexCohomologyEulerClass_eq_pullback_of_iso hP h r hPdim hr p
      (AtiyahSinger.ComplexBundle.Iso.refl P)).symm)
  rw [ContinuousHermitianMetric.complexCohomologyEulerClass_eq_prod_of_lineSplitting r L hL hline
    hP hPdim e]
  exact esymm_top _

end IndexInterop
