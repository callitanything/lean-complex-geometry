module

public import ComplexGeometry.Manifold.Canonical.Coordinates.PowerBundle
public import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The space of roots of a pluricanonical frame

The construction takes place in the total space of the canonical bundle. The value
stored at a point is measured in the preferred chart at its base point. Continuity
is tested in a single trivialization, which need not be the preferred one.
-/

@[expose] public noncomputable section

open Bundle Set Function
open scoped Manifold ContDiff Topology

namespace ComplexGeometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] {n : ℕ}
  {s : canonicalPower E M n} {hn : 0 < n} {hs : ∀ x, s.val x ≠ 0}

/-- The equation in the preferred frame cuts out the canonical cover inside the
canonical bundle. Positivity and the frame condition exclude branching. -/
structure CanonicalRoot (s : canonicalPower E M n) (hn : 0 < n) (hs : ∀ x, s.val x ≠ 0) where
  base : M
  value : ℂ
  equation : value ^ n = s.val base

namespace CanonicalRoot

@[ext] theorem ext {r t : CanonicalRoot s hn hs} (h : r.base = t.base)
    (k : r.value = t.value) : r = t := by
  cases r
  cases t
  congr

theorem value_ne_zero (r : CanonicalRoot s hn hs) : r.value ≠ 0 := by
  intro h
  exact hs r.base (r.equation.symm.trans (by rw [h, zero_pow hn.ne']))

/-- The fiber coordinate in a fixed trivialization. -/
def coord (p : M) (r : CanonicalRoot s hn hs) : ℂ :=
  transition E r.base p r.base * r.value

@[simp] theorem coord_base (r : CanonicalRoot s hn hs) : coord r.base r = r.value := by
  rw [coord, transition_self (mem_chart_source E r.base), one_mul]

theorem coord_pow (p : M) (r : CanonicalRoot s hn hs) :
    coord p r ^ n = powerCoeff E n s.val p r.base := by
  rw [coord, mul_pow, r.equation, powerCoeff, zpow_natCast]

theorem coord_ne_zero (p : M) (r : CanonicalRoot s hn hs)
    (hr : r.base ∈ (chartAt E p).source) : coord p r ≠ 0 :=
  mul_ne_zero (transition_ne_zero (mem_chart_source E r.base) hr) r.value_ne_zero

instance instMulAction : MulAction (rootsOfUnity n ℂ) (CanonicalRoot s hn hs) where
  smul ζ r := ⟨r.base, (ζ.val : ℂ) * r.value, by
    rw [mul_pow, (mem_rootsOfUnity' _ _).mp ζ.property, one_mul, r.equation]⟩
  one_smul r := ext rfl (one_mul _)
  mul_smul a b r := ext rfl (mul_assoc _ _ _)

@[simp] theorem base_smul (ζ : rootsOfUnity n ℂ) (r : CanonicalRoot s hn hs) :
    (ζ • r).base = r.base := rfl

@[simp] theorem value_smul (ζ : rootsOfUnity n ℂ) (r : CanonicalRoot s hn hs) :
    (ζ • r).value = (ζ.val : ℂ) * r.value := rfl

theorem coord_smul (ζ : rootsOfUnity n ℂ) (p : M) (r : CanonicalRoot s hn hs) :
    coord p (ζ • r) = (ζ.val : ℂ) * coord p r := by
  rw [coord, coord, value_smul, base_smul, mul_left_comm]

theorem smul_injective (r : CanonicalRoot s hn hs) :
    Injective fun ζ : rootsOfUnity n ℂ ↦ ζ • r := by
  intro a b h
  exact Subtype.ext (Units.ext (mul_right_cancel₀ r.value_ne_zero (congrArg value h)))

theorem existsUnique_smul {r t : CanonicalRoot s hn hs} (h : r.base = t.base) :
    ∃! ζ : rootsOfUnity n ℂ, ζ • r = t := by
  let u := Units.mk0 (t.value / r.value) (div_ne_zero t.value_ne_zero r.value_ne_zero)
  have hu : u ∈ rootsOfUnity n ℂ := by
    rw [mem_rootsOfUnity']
    change (t.value / r.value) ^ n = 1
    rw [div_pow, t.equation, r.equation, h, div_self (hs t.base)]
  have he : (⟨u, hu⟩ : rootsOfUnity n ℂ) • r = t :=
    ext h (div_mul_cancel₀ _ r.value_ne_zero)
  exact ⟨_, he, fun _ hb ↦ smul_injective r (hb.trans he.symm)⟩

theorem surjective_base : Surjective (base (s := s) (hn := hn) (hs := hs)) := by
  intro y
  obtain ⟨v, hv⟩ := IsAlgClosed.exists_pow_nat_eq (s.val y) hn
  exact ⟨⟨y, v, hv⟩, rfl⟩

theorem card_fiber (y : M) : Nat.card {r : CanonicalRoot s hn hs // r.base = y} = n := by
  obtain ⟨r, rfl⟩ := surjective_base (hn := hn) (hs := hs) y
  let f : rootsOfUnity n ℂ → {t : CanonicalRoot s hn hs // t.base = r.base} :=
    fun ζ ↦ ⟨ζ • r, rfl⟩
  have h : Bijective f := by
    refine ⟨fun _ _ he ↦ smul_injective r (congrArg Subtype.val he), ?_⟩
    rintro ⟨t, ht⟩
    obtain ⟨ζ, he, _⟩ := existsUnique_smul ht.symm
    exact ⟨ζ, Subtype.ext he⟩
  let : NeZero n := ⟨hn.ne'⟩
  exact (Nat.card_congr (Equiv.ofBijective f h).symm).trans (Complex.card_rootsOfUnity n)

variable [FiniteDimensional ℂ E]

/-- The inclusion into the total space of the canonical bundle. -/
def point (r : CanonicalRoot s hn hs) : (powerBundleCore E M 1).TotalSpace :=
  TotalSpace.mk' ℂ r.base r.value

instance instTopologicalSpace : TopologicalSpace (CanonicalRoot s hn hs) :=
  TopologicalSpace.induced point inferInstance

theorem isEmbedding_point : Topology.IsEmbedding (point (s := s) (hn := hn) (hs := hs)) :=
  ⟨⟨rfl⟩, fun _ _ h ↦ ext (congrArg (fun p ↦ p.proj) h)
    (congrArg (fun p : (powerBundleCore E M 1).TotalSpace ↦ (p.snd : ℂ)) h)⟩

theorem continuous_base : Continuous (base (s := s) (hn := hn) (hs := hs)) := by
  exact (FiberBundle.continuous_proj ℂ (powerBundleCore E M 1).Fiber).comp
    isEmbedding_point.continuous

theorem continuousAt_iff {X : Type*} [TopologicalSpace X] {f : X → CanonicalRoot s hn hs}
    {x : X} {p : M} (hp : (f x).base ∈ (chartAt E p).source) :
    ContinuousAt f x ↔ ContinuousAt (base ∘ f) x ∧ ContinuousAt (coord p ∘ f) x := by
  let e := ((powerBundleCore E M 1).localTriv p).toOpenPartialHomeomorph
  have he : e ∘ point ∘ f = fun y ↦ ((f y).base, coord p (f y)) := by
    funext y
    change (_, transition E (f y).base p (f y).base ^ (1 : ℤ) * (f y).value) = _
    rw [zpow_one]
    rfl
  have aux (hb : ContinuousAt (base ∘ f) x) :
      ContinuousAt f x ↔ ContinuousAt (fun y ↦ ((f y).base, coord p (f y))) x := by
    rw [isEmbedding_point.isInducing.continuousAt_iff,
      e.continuousAt_iff_continuousAt_comp_left, he]
    exact hb.preimage_mem_nhds ((chartAt E p).open_source.mem_nhds hp)
  exact ⟨fun h ↦
    let hb := continuous_base.continuousAt.comp h
    ⟨hb, ((aux hb).mp h).snd⟩, fun ⟨hb, hc⟩ ↦ (aux hb).mpr (hb.prodMk hc)⟩

theorem continuousAt_coord {r : CanonicalRoot s hn hs} {p : M}
    (hp : r.base ∈ (chartAt E p).source) : ContinuousAt (coord p) r :=
  ((continuousAt_iff (f := id) (x := r) hp).mp continuousAt_id).2

instance instT2Space [T2Space M] : T2Space (CanonicalRoot s hn hs) := by
  refine t2Space_iff_disjoint_nhds.mpr fun r t h ↦ ?_
  by_cases hb : r.base = t.base
  · have hr := mem_chart_source E r.base
    have ht : t.base ∈ (chartAt E r.base).source := hb ▸ mem_chart_source E t.base
    have hne : coord r.base r ≠ coord r.base t := by
      rw [coord_base, hb, coord_base]
      exact fun he ↦ h (ext hb he)
    exact (continuousAt_coord hr (r := r)).disjoint (disjoint_nhds_nhds.mpr hne)
      (continuousAt_coord ht)
  · exact (continuous_base.continuousAt (x := r)).disjoint
      (disjoint_nhds_nhds.mpr hb) continuous_base.continuousAt


theorem continuous_smul (ζ : rootsOfUnity n ℂ) :
    Continuous (fun r : CanonicalRoot s hn hs ↦ ζ • r) := by
  refine continuous_iff_continuousAt.mpr fun r ↦ ?_
  have hp := mem_chart_source E r.base
  apply (continuousAt_iff (p := r.base) hp).mpr
  refine ⟨continuous_base.continuousAt, ?_⟩
  exact (continuousAt_const.mul (continuousAt_coord (r := r) hp)).congr_of_eventuallyEq
    (.of_forall fun t ↦ coord_smul ζ _ t)

theorem isLocalHomeomorph_base :
    IsLocalHomeomorph (base (s := s) (hn := hn) (hs := hs)) := by
  classical
  intro r
  obtain ⟨a, ha, he⟩ := (isCoveringMapOn_npow (𝕜 := ℂ) n (by exact_mod_cast hn.ne')
    ).isLocalHomeomorphOn r.value (pow_ne_zero _ r.value_ne_zero)
  let p := r.base
  let g := powerCoeff E n s.val p
  let V := (chartAt E p).source ∩ g ⁻¹' a.target
  let U := (base (s := s) (hn := hn) (hs := hs)) ⁻¹' V ∩ coord p ⁻¹' a.source
  have hg : ContinuousOn g (chartAt E p).source := (s.property p).continuousOn
  have hV : IsOpen V := hg.isOpen_inter_preimage (chartAt E p).open_source a.open_target
  have hU : IsOpen U := by
    refine ContinuousOn.isOpen_inter_preimage ?_ (hV.preimage continuous_base) a.open_source
    exact fun t ht ↦ (continuousAt_coord (r := t) ht.1).continuousWithinAt
  have hpow (z : ℂ) : a z = z ^ n := congrFun he.symm z
  have hcomp (t : CanonicalRoot s hn hs) : a (coord p t) = g t.base :=
    (hpow _).trans (coord_pow _ _)
  have hr : r ∈ U := by
    have hc : coord p r ∈ a.source := by simpa [p] using ha
    exact ⟨⟨mem_chart_source E p, show g r.base ∈ a.target from (hcomp r) ▸ a.map_source hc⟩, hc⟩
  have ht (y : M) (hy : y ∈ V) : transition E y p y ≠ 0 :=
    transition_ne_zero (mem_chart_source E y) hy.1
  have hroot (y : M) (hy : y ∈ V) :
      (a.symm (g y) / transition E y p y) ^ n = s.val y := by
    rw [div_pow, ← hpow, a.right_inv hy.2, div_eq_iff (pow_ne_zero _ (ht y hy))]
    change powerCoeff E n s.val p y = _
    rw [powerCoeff, zpow_natCast, mul_comm]
  let b : M → CanonicalRoot s hn hs := fun y ↦
    if h : y ∈ V then ⟨y, a.symm (g y) / transition E y p y, hroot y h⟩ else r
  have hb : EqOn (base ∘ b) id V := by
    intro y hy
    simp only [comp_apply, b, dite_eq_left hy, id_eq]
  have hc : EqOn (coord p ∘ b) (a.symm ∘ g) V := by
    intro y hy
    simp only [comp_apply, b, dite_eq_left hy, coord, mul_div_cancel₀ _ (ht y hy)]
  have hmap : MapsTo b V U := by
    intro y hy
    exact ⟨show (base ∘ b) y ∈ V from (hb hy).symm ▸ hy,
      show (coord p ∘ b) y ∈ a.source from (hc hy).symm ▸ a.symm.map_source hy.2⟩
  have hleft : LeftInvOn b base U := by
    intro t ht'
    have h1 : (b t.base).base = t.base := hb ht'.1
    have h2 : coord p (b t.base) = coord p t :=
      (hc ht'.1).trans (by rw [comp_apply, ← hcomp, a.left_inv ht'.2])
    rw [coord, coord, h1] at h2
    exact ext h1 (mul_left_cancel₀ (ht _ ht'.1) h2)
  have hcont : ContinuousOn b V := by
    intro y hy
    have hm : (b y).base ∈ (chartAt E p).source := (hmap hy).1.1
    apply ContinuousAt.continuousWithinAt
    apply (continuousAt_iff hm).mpr
    have hny := hV.mem_nhds hy
    exact ⟨continuousAt_id.congr_of_eventuallyEq (hb.eventuallyEq_of_mem hny),
      ((a.symm.continuousAt hy.2).comp
        (hg.continuousAt ((chartAt E p).open_source.mem_nhds hy.1))).congr_of_eventuallyEq
          (hc.eventuallyEq_of_mem hny)⟩
  exact ⟨{ toFun := base, invFun := b, source := U, target := V
           map_source' := fun _ h ↦ h.1, map_target' := hmap
           left_inv' := hleft, right_inv' := fun _ hy ↦ hb hy
           open_source := hU, open_target := hV
           continuousOn_toFun := continuous_base.continuousOn
           continuousOn_invFun := hcont }, hr, rfl⟩

end CanonicalRoot
end ComplexGeometry
