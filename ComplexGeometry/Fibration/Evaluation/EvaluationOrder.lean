module

public import ComplexGeometry.Fibration.DirectImage.Frame.DirectGenerator
public import ComplexGeometry.Fibration.DirectImage.Map
public import ComplexGeometry.Fibration.Evaluation.Ratio.FibreRatio
public import ComplexGeometry.Fibration.Evaluation.Ratio.FirstFibreOrder

/-!
# An evaluation section has order zero along the whole fibre

The multiplier may vanish on components. A whole fibre factor would
also make the image of a local generator divisible by a base parameter.
-/

public section

open CategoryTheory Opposite Function Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

namespace ComplexGeometry.LineCocycle

variable {E ι κ : Type*} {M B : Type}
  [NormedAddCommGroup E] [NormedSpace ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace B] [ChartedSpace ℂ B] [IsManifold 𝓘(ℂ) ∞ B]
  {p : M → B} (hp : ContMDiff 𝓘(ℂ, E) 𝓘(ℂ) ∞ p)
  {A : LineCocycle ℂ B ι} {K : LineCocycle E M κ}

variable {a : (A.pullback hp).Hom K} (ha : IsIso (directMap hp a))
  (ho : IsOpenMap p) {b : B}

include ho ha

theorem verticalOrder_eq_zero_of_isIso_directMap {n : ℕ}
    (hn : HasVerticalOrderAt hp a b n) : n = 0 := by
  by_contra hn0
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  obtain ⟨U, hbU, hU, t, ht, htval, w, hw, hres⟩ := hn.exists_on ho (A.mem_domain b)
  let s := A.localFrame hU
  have hs : s.val ⟨b, hbU⟩ ≠ 0 := A.localFrame_ne_zero hU ⟨b, hbU⟩
  have ht0 : t ⟨b, hbU⟩ = 0 := (ht.eq_zero_iff _).mpr rfl
  have hnot := not_divides_directApp hp (asIso (directMap hp a)) s t hs ht0
  apply hnot
  apply scalarSection_divides_iff.mpr
  let V := fibreTube hp.continuous U
  let T := holomorphicPullback (contMDiff_tubeProjection hp U) t
  let w' : ((A.pullback hp).restrict V).Hom (K.restrict V) := w
  refine ⟨(T ^ n) • w'.mapSections (A.pullbackOn hp U s), ?_⟩
  apply Subtype.ext
  funext x
  have hwx := congrFun (congrArg Subtype.val hw) x
  change a.val x.val = T x ^ (n + 1) * w.val x at hwx
  change a.val x.val * s.val (tubeProjection hp.continuous U x) =
    T x * (T x ^ n * (w.val x * s.val (tubeProjection hp.continuous U x)))
  rw [hwx, pow_succ]
  ring

theorem fibreRatio_lt_one_of_isIso_directMap (hc : IsClosedMap p)
    (hs : Surjective p) {q : ℚ} (hq : HasFibreRatioAt hp a b q) : q < 1 := by
  have hh : ⌊q⌋₊ = 0 := verticalOrder_eq_zero_of_isIso_directMap hp ha ho
    (hq.order_one ho hc hs)
  by_contra hq1
  have hle : (1 : ℚ) ≤ q := le_of_not_gt hq1
  have hfloor : 1 ≤ ⌊q⌋₊ := Nat.le_floor hle
  omega

end ComplexGeometry.LineCocycle
