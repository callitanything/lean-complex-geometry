module

public import PaperLib.Analysis.SeveralComplexVariables.HartogsExtension.Figure
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-!
# Removing a closed subset of a slice

In coordinates adapted to a smooth submanifold of complex codimension two, a singular
set has two vanishing coordinates. Here the second condition can be any closed set
with dense complement. The target can be a complex Banach space.
-/

public section

open Set Metric

namespace ComplexGeometry

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
  {U : Set (ℂ × (Fin n → ℂ))} {f : ℂ × (Fin n → ℂ) → F}

omit [CompleteSpace F] in
private theorem eqOn_of_eqOn_off_slice {T : Set (ℂ × (Fin n → ℂ))}
    (hT : IsOpen T) (c : ℂ) (S : Set (Fin n → ℂ))
    {a b : ℂ × (Fin n → ℂ) → F}
    (ha : DifferentiableOn ℂ a T) (hb : DifferentiableOn ℂ b T)
    (hab : EqOn a b (T \ ({c} ×ˢ S))) : EqOn a b T := by
  have hdense : Dense (({c} ×ˢ S : Set (ℂ × (Fin n → ℂ)))ᶜ) := by
    apply ((dense_compl_singleton c).prod (dense_univ : Dense (univ : Set (Fin n → ℂ)))).mono
    intro x hx
    simp only [mem_prod, mem_compl_iff, mem_singleton_iff, mem_univ, and_true] at hx ⊢
    intro h
    exact hx h.1
  apply hab.of_subset_closure ha.continuousOn hb.continuousOn sdiff_subset
  simpa [Set.sdiff_eq] using hdense.open_subset_closure_inter hT

private theorem local_extension_off_slice (hU : IsOpen U) (c : ℂ)
    {S : Set (Fin n → ℂ)} (hS : IsClosed S) (hd : Dense Sᶜ)
    (hf : DifferentiableOn ℂ f (U \ ({c} ×ˢ S))) {z : ℂ × (Fin n → ℂ)} (hz : z ∈ U) :
    ∃ T, IsOpen T ∧ z ∈ T ∧ T ⊆ U ∧
      ∃ g, DifferentiableOn ℂ g T ∧ EqOn g f (T \ ({c} ×ˢ S)) := by
  by_cases hc : z.1 = c
  · obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp hU z hz
    let V : Set (Fin n → ℂ) := ball z.2 r
    let W : Set (Fin n → ℂ) := V ∩ Sᶜ
    have hVo : IsOpen V := isOpen_ball
    have hVc : IsConnected V := (convex_ball z.2 r).isConnected (nonempty_ball.mpr hr)
    have hWo : IsOpen W := hVo.inter hS.isOpen_compl
    have hWne : W.Nonempty := hd.inter_open_nonempty V hVo (nonempty_ball.mpr hr)
    have hWV : W ⊆ V := inter_subset_left
    have hTsub : Complex.hartogsAmbient c r V ⊆ U := by
      have hz_eq : z = (c, z.2) := Prod.ext hc rfl
      rw [hz_eq, ← ball_prod_same] at hrsub
      simpa only [Complex.hartogsAmbient_def, V] using hrsub
    have hfig : Complex.hartogsFigure c 0 r V W =
        Complex.hartogsAmbient c r V \ ({c} ×ˢ S) := by
      ext w
      simp only [Complex.mem_hartogsFigure_iff, Complex.mem_hartogsAmbient_iff,
        mem_sdiff, mem_prod, mem_singleton_iff, mem_inter_iff, mem_compl_iff, W]
      simp only [mem_ball_iff_norm, norm_pos_iff, sub_ne_zero]
      tauto
    have hfd : DifferentiableOn ℂ f (Complex.hartogsFigure c 0 r V W) := by
      rw [hfig]
      exact hf.mono (sdiff_subset_sdiff_left hTsub)
    obtain ⟨g, hgd, hgf, -⟩ := Complex.exists_differentiableOn_hartogsAmbient_eqOn
      (le_refl 0) hr hVo hVc hWo hWne hWV hfd
    refine ⟨Complex.hartogsAmbient c r V, Complex.isOpen_hartogsAmbient hVo, ?_, hTsub,
      g, hgd, ?_⟩
    · simp [Complex.mem_hartogsAmbient_iff, V, hc, hr]
    · simpa only [hfig] using hgf
  · have hclosed : IsClosed ({c} ×ˢ S : Set (ℂ × (Fin n → ℂ))) := isClosed_singleton.prod hS
    have hzoff : z ∈ U \ ({c} ×ˢ S) := by
      refine ⟨hz, ?_⟩
      simp [hc]
    refine ⟨U \ ({c} ×ˢ S), hU.inter hclosed.isOpen_compl, hzoff, sdiff_subset, f, hf, ?_⟩
    exact fun _ _ => rfl

/-- Holomorphic extension across a closed subset of a coordinate slice whose complement
in that slice is dense. Uniqueness holds on the given open set, component by component. -/
theorem exists_extension_off_slice (hU : IsOpen U) (c : ℂ)
    {S : Set (Fin n → ℂ)} (hS : IsClosed S) (hd : Dense Sᶜ)
    (hf : DifferentiableOn ℂ f (U \ ({c} ×ˢ S))) :
    ∃ g, DifferentiableOn ℂ g U ∧ EqOn g f (U \ ({c} ×ˢ S)) ∧
      ∀ h, DifferentiableOn ℂ h U → EqOn h f (U \ ({c} ×ˢ S)) → EqOn h g U := by
  classical
  choose T hTo hxt hsub g hgd hgf using
    fun x : U => local_extension_off_slice hU c hS hd hf x.property
  let G : ℂ × (Fin n → ℂ) → F := fun x => if hx : x ∈ U then g ⟨x, hx⟩ x else f x
  have hlocal (x : U) : EqOn G (g x) (T x) := by
    intro y hy
    have hyU : y ∈ U := hsub x hy
    let y' : U := ⟨y, hyU⟩
    have heq : EqOn (g y') (g x) (T y' ∩ T x) := by
      apply eqOn_of_eqOn_off_slice ((hTo y').inter (hTo x)) c S
        ((hgd y').mono inter_subset_left) ((hgd x).mono inter_subset_right)
      intro w hw
      exact (hgf y' ⟨hw.1.1, hw.2⟩).trans (hgf x ⟨hw.1.2, hw.2⟩).symm
    simpa [G, hyU, y'] using heq ⟨hxt y', hy⟩
  have hGd : DifferentiableOn ℂ G U := by
    intro x hx
    let x' : U := ⟨x, hx⟩
    have hdiff : DifferentiableOn ℂ G (T x') := (hgd x').congr (hlocal x')
    exact (hdiff.differentiableAt ((hTo x').mem_nhds (hxt x'))).differentiableWithinAt
  have hGf : EqOn G f (U \ ({c} ×ˢ S)) := by
    intro x hx
    let x' : U := ⟨x, hx.1⟩
    exact (hlocal x' (hxt x')).trans (hgf x' ⟨hxt x', hx.2⟩)
  refine ⟨G, hGd, hGf, ?_⟩
  intro h hhd hhf
  exact eqOn_of_eqOn_off_slice hU c S hhd hGd (fun x hx => (hhf hx).trans (hGf hx).symm)

/-- In particular, the two equations defining a coordinate plane may be removed.
For `n = 2` this is the extension across a smooth curve in a threefold in local coordinates. -/
theorem exists_extension_off_coordinate_plane (hU : IsOpen U) (i : Fin n)
    (hf : DifferentiableOn ℂ f (U \ {z | z.1 = 0 ∧ z.2 i = 0})) :
    ∃ g, DifferentiableOn ℂ g U ∧ EqOn g f (U \ {z | z.1 = 0 ∧ z.2 i = 0}) ∧
      ∀ h, DifferentiableOn ℂ h U → EqOn h f (U \ {z | z.1 = 0 ∧ z.2 i = 0}) →
        EqOn h g U := by
  have hclosed : IsClosed {w : Fin n → ℂ | w i = 0} :=
    isClosed_eq (continuous_apply i) continuous_const
  have hdense : Dense ({w : Fin n → ℂ | w i = 0}ᶜ) := by
    have hd0 : Dense ({(0 : ℂ)}ᶜ) := dense_compl_singleton 0
    simpa only [Set.preimage_compl, Set.preimage_singleton] using
      hd0.preimage (isOpenMap_eval i)
  have heq : ({z | z.1 = 0 ∧ z.2 i = 0} : Set (ℂ × (Fin n → ℂ))) =
      ({(0 : ℂ)} ×ˢ {w : Fin n → ℂ | w i = 0}) := by
    ext z
    simp
  rw [heq] at hf ⊢
  exact exists_extension_off_slice hU 0 hclosed hdense hf

end ComplexGeometry
