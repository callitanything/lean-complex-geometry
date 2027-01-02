module

public import ComplexGeometry.Analysis.Hypersurface.Prime.PrimePartition
public import ComplexGeometry.Analysis.Hypersurface.Branches.GenericRootDensity
public import ComplexGeometry.Analysis.Hypersurface.Branches.SelectedExtension
public import ComplexGeometry.Analysis.Preparation.WeierstrassPreparation
public import Mathlib.Analysis.Analytic.Order
import ComplexGeometry.Analysis.Disc.Root.DiscStability

/-!
# Local connectedness along a prime equation of finite vertical order

The two complementary selections on generic fibers extend analytically
by boundedness. Their zero sets determine the partition by density.
-/

public section

open Filter Function Set
open scoped Topology

namespace ComplexGeometry

open Metric
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F G : E × ℂ → ℂ} {a : E} {z c : ℂ} {r : ℝ}

open SeveralComplexVariables SeveralComplexVariables.AnalyticGerm

variable [FiniteDimensional ℂ E]

theorem IsClopenOnGerm.of_finite_order {A : Set (E × ℂ)}
    (hs : IsClopenOnGerm {p | F p = 0 ∧ G p ≠ 0} A (a, c))
    (hF : AnalyticAt ℂ F (a, c)) (hp : Prime (ofAnalyticAt F hF))
    (hG : AnalyticAt ℂ G (a, c))
    (hn : analyticOrderAt (fun z ↦ F (a, z)) c ≠ ⊤) :
    (∀ᶠ p in 𝓝 (a, c), F p = 0 → G p ≠ 0 → p ∈ A) ∨
    (∀ᶠ p in 𝓝 (a, c), F p = 0 → G p ≠ 0 → p ∉ A) := by
  let S : Set (E × ℂ) := {p | F p = 0 ∧ G p ≠ 0}
  have hY : ∀ᶠ p in 𝓝 (a,c), AnalyticAt ℂ G p ∧
      (p ∈ S → ∀ᶠ q in 𝓝 p, q ∈ S → (q ∈ A ↔ p ∈ A)) :=
    hG.eventually_analyticAt.and hs
  obtain ⟨r, h, hFa, hzeros, hYa⟩ := exists_weierstrassDisc hF hn hY
  have hGa : ∀ z ∈ closedBall c r, AnalyticAt ℂ G (a,z) :=
    fun z hz ↦ (hYa.self_of_nhds z hz).1
  obtain ⟨d,D,hD,hDn,hcount⟩ := h.exists_generic_count hFa hGa
  let T : Set (E × ℂ) := {p | D p.1 ≠ 0}
  have hroot (p : E × ℂ) (hp : p.2 ∈ discRoots F G c r p.1) : p ∈ S := by
    by_cases hd : IsWeierstrassDisc (fun z ↦ F (p.1,z)) c r
    · exact ⟨(hd.mem_discRoots.mp hp).2.1, (hd.mem_discRoots.mp hp).2.2⟩
    · simp [discRoots, hd] at hp
  have hlocal : ∀ᶠ b in 𝓝 a, ∀ w ∈ discRoots F G c r b,
      ∀ᶠ q : E × ℂ in 𝓝 (b,w), q.2 ∈ discRoots F G c r q.1 →
        (q ∈ A ↔ (b,w) ∈ A) := by
    filter_upwards [hYa, h.eventually (fun _ ↦ rfl) hFa] with b hb hdisc w hw
    have hball : w ∈ ball c r := (hdisc.mem_discRoots.mp hw).1
    exact (hb w (ball_subset_closedBall hball)).2 (hroot (b,w) hw) |>.mono
      (fun q hq hqr ↦ hq (hroot q hqr))
  obtain ⟨u,hu,huEq⟩ := h.exists_selected_extension hFa hGa hD hcount hlocal
  have hlocal' : ∀ᶠ b in 𝓝 a, ∀ w ∈ discRoots F G c r b,
      ∀ᶠ q : E × ℂ in 𝓝 (b,w), q.2 ∈ discRoots F G c r q.1 →
        (q ∈ Aᶜ ↔ (b,w) ∈ Aᶜ) := by
    filter_upwards [hlocal] with b hb w hw
    filter_upwards [hb w hw] with q hq hqr
    exact not_congr (hq hqr)
  obtain ⟨v,hv,hvEq⟩ := h.exists_selected_extension hFa hGa hD hcount hlocal'
  have hdense : ∀ᶠ p in 𝓝 (a,c), p ∈ S → p ∈ closure (S ∩ T) := by
    filter_upwards [h.closure_generic_discRoots hFa hGa hD hDn] with p hp hpS
    apply closure_mono (s := {q : E × ℂ | D q.1 ≠ 0 ∧ q.2 ∈ discRoots F G c r q.1}) ?_
      (hp hpS.1 hpS.2)
    intro q hq
    exact ⟨hroot q hq.2, hq.1⟩
  have hpb : ∀ᶠ p : E × ℂ in 𝓝 (a,c),
      IsWeierstrassDisc (fun z ↦ F (p.1,z)) c r ∧ p.2 ∈ ball c r := by
    simpa only [nhds_prod_eq, mem_ball] using
      (h.eventually (fun _ ↦ rfl) hFa).prod_mk (ball_mem_nhds c h.pos)
  have hu' : ∃ u : E × ℂ → ℂ, AnalyticAt ℂ u (a,c) ∧
      ∀ᶠ p in 𝓝 (a,c), p ∈ S ∩ T → (u p = 0 ↔ p ∈ A) := by
    refine ⟨u, hu, ?_⟩
    filter_upwards [huEq, hpb] with p hp hpb hpST
    have hr : p.2 ∈ discRoots F G c r p.1 :=
      hpb.1.mem_discRoots.mpr ⟨hpb.2, hpST.1.1, hpST.1.2⟩
    simpa [hr] using hp hpST.2
  have hv' : ∃ v : E × ℂ → ℂ, AnalyticAt ℂ v (a,c) ∧
      ∀ᶠ p in 𝓝 (a,c), p ∈ S ∩ T → (v p = 0 ↔ p ∉ A) := by
    refine ⟨v, hv, ?_⟩
    filter_upwards [hvEq, hpb] with p hp hpb hpST
    have hr : p.2 ∈ discRoots F G c r p.1 :=
      hpb.1.mem_discRoots.mpr ⟨hpb.2, hpST.1.1, hpST.1.2⟩
    simpa [hr] using hp hpST.2
  obtain hh | hh := hs.eventually_or_eventually_not hF hp hG
    (Eventually.of_forall (fun _ ↦ Iff.rfl)) hdense hu' hv'
  · left
    filter_upwards [hh] with p hp hpF hpG
    exact hp ⟨hpF, hpG⟩
  · right
    filter_upwards [hh] with p hp hpF hpG
    exact hp ⟨hpF, hpG⟩

end ComplexGeometry
