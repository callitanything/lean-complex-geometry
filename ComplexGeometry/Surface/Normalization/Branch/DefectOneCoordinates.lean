module

import ComplexGeometry.Surface.Normalization.Branch.DefectOneDifferential
import ComplexGeometry.Surface.Intersection.Local.TransverseLength
import ComplexGeometry.Surface.Intersection.Equation.CenteredPair
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
public import ComplexGeometry.Curve.Normalization.LocalDefect
public import ComplexGeometry.Manifold.Chart.ChartDifferential
import ComplexGeometry.Curve.Germ.CurveGermParameter
import ComplexGeometry.Surface.Intersection.Equation.LengthOne
import ComplexGeometry.Surface.Intersection.Equation.PairDifferential
import ComplexGeometry.Surface.Normalization.Branch.DefectOneParameters
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-! # Coordinates at a one-branch defect-one point -/

@[expose] public noncomputable section
open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology
namespace ComplexGeometry
open Module holomorphicGerms LineCocycle

variable {E X B : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace B] [ChartedSpace ℂ B]
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  [IsManifold 𝓘(ℂ) ∞ B] [T2Space X] [T2Space B]
  {S : Set X} {i : B → X}

omit [T2Space B] in
/-- An order-four relation between the square and cube of a curve parameter
has zero constant coefficients. -/
theorem parameter_square_cube_coefficients (b : B) (a c : ℂ) {g : B → ℂ}
    (hg : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g b)
    (he : ∀ᶠ z in 𝓝 b, a * curveParameter b z ^ 2 + c * curveParameter b z ^ 3 =
      curveParameter b z ^ 4 * g z) : a = 0 ∧ c = 0 := by
  let t := parameter b
  let A : holomorphicGerms ℂ b := algebraMap ℂ _ a
  let C : holomorphicGerms ℂ b := algebraMap ℂ _ c
  let G : holomorphicGerms ℂ b := ofFun hg
  have ht := contMDiffAt_curveParameter b
  have hleft : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞
      (fun z ↦ a * curveParameter b z ^ 2 + c * curveParameter b z ^ 3) b :=
    (contMDiffAt_const.mul (ht.pow 2)).add (contMDiffAt_const.mul (ht.pow 3))
  have hright : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞
      (fun z ↦ curveParameter b z ^ 4 * g z) b := (ht.pow 4).mul hg
  have hrel : A * t^2 + C * t^3 = t^4 * G := by
    change ofFun hleft = ofFun hright
    exact (ofFun_eq_iff hleft hright).mpr he
  have hz : t * (t * (A + C * t - t^2 * G)) = 0 := by
    linear_combination hrel
  have hz' : A + C * t - t^2 * G = 0 := by
    exact (parameter_mul_eq_zero_iff _).mp ((parameter_mul_eq_zero_iff _).mp hz)
  have ha : a = 0 := by
    have hv := congrArg value hz'
    simpa [A,C,G,t] using hv
  subst a
  have hz2 : t * (C - t * G) = 0 := by
    dsimp [A] at hz'
    simp only [map_zero,zero_add] at hz'
    linear_combination hz'
  have hz3 : C - t * G = 0 := (parameter_mul_eq_zero_iff _).mp hz2
  have hc : c = 0 := by
    have hv := congrArg value hz3
    simpa [C,G,t] using hv
  exact ⟨rfl,hc⟩


namespace IsCurveNormalization

omit [T2Space X] [T2Space B] in
/-- At a ramification point, an ambient germ with zero value and differential
pulls back with order at least four. -/
theorem pullback_parameter_four_dvd (h : IsCurveNormalization E S i)
    (e : E ≃L[ℂ] ℂ × ℂ) (b : B)
    (hz : mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b = 0)
    {f : X → ℂ} (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f (i b)) (hf0 : f (i b) = 0)
    (hdf : modelDifferential E ℂ f (i b) = 0) :
    ∃ g : B → ℂ, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ g b ∧
      ∀ᶠ z in 𝓝 b, f (i z) = curveParameter b z ^ 4 * g z := by
  obtain ⟨r,s,hr,hs,hr0,hs0,hpair⟩ := exists_centered_pair e (i b)
  have hlen := (finrank_pair_eq_one_iff_injective e hr hs hr0 hs0).mpr hpair.1
  have hmem := (finrank_pair_eq_one_iff (a := ofFun hr) (b := ofFun hs) hr0 hs0).mp hlen
    (ofFun hf) (by simpa using hf0)
  obtain ⟨a,c,he⟩ := Ideal.mem_span_pair.mp hmem
  obtain ⟨p,hp,rfl⟩ := exists_rep a
  obtain ⟨q,hq,rfl⟩ := exists_rep c
  have hid := (ofFun_eq_iff hf ((hp.mul hr).add (hq.mul hs))).mp he.symm
  have h₁ := (hp.mdifferentiableAt (by simp)).hasMFDerivAt.mul
    (hr.mdifferentiableAt (by simp)).hasMFDerivAt
  have h₂ := (hq.mdifferentiableAt (by simp)).hasMFDerivAt.mul
    (hs.mdifferentiableAt (by simp)).hasMFDerivAt
  have hde := ((h₁.add h₂).congr_of_eventuallyEq_abuse hid).mfderiv
  have hformula (v : E) : modelDifferential E ℂ f (i b) v =
      p (i b) * modelDifferential E ℂ r (i b) v + r (i b) * modelDifferential E ℂ p (i b) v +
      (q (i b) * modelDifferential E ℂ s (i b) v + s (i b) * modelDifferential E ℂ q (i b) v) :=
    congrArg (fun D : TangentSpace 𝓘(ℂ,E) (i b) →L[ℂ] ℂ ↦ D v) hde
  obtain ⟨v,hv⟩ := hpair.2 (1,0)
  obtain ⟨w,hw⟩ := hpair.2 (0,1)
  have hv1 : modelDifferential E ℂ r (i b) v = 1 := congrArg Prod.fst hv
  have hv2 : modelDifferential E ℂ s (i b) v = 0 := congrArg Prod.snd hv
  have hw1 : modelDifferential E ℂ r (i b) w = 0 := congrArg Prod.fst hw
  have hw2 : modelDifferential E ℂ s (i b) w = 1 := congrArg Prod.snd hw
  have hp0 : p (i b) = 0 := by
    have hh := hformula v
    simpa [hdf,hr0,hs0,hv1,hv2] using hh.symm
  have hq0 : q (i b) = 0 := by
    have hh := hformula w
    simpa [hdf,hr0,hs0,hw1,hw2] using hh.symm
  obtain ⟨P,hP,hP'⟩ := h.pullback_parameter_square_dvd b hz hp hp0
  obtain ⟨Q,hQ,hQ'⟩ := h.pullback_parameter_square_dvd b hz hq hq0
  obtain ⟨R,hR,hR'⟩ := h.pullback_parameter_square_dvd b hz hr hr0
  obtain ⟨T,hT,hT'⟩ := h.pullback_parameter_square_dvd b hz hs hs0
  refine ⟨fun z ↦ P z * R z + Q z * T z, (hP.mul hR).add (hQ.mul hT),?_⟩
  filter_upwards [(h.holomorphic b).continuousAt.eventually hid,hP',hQ',hR',hT']
    with z hez hpz hqz hrz hsz
  rw [hez]
  change p (i z) * r (i z) + q (i z) * s (i z) = _
  rw [hpz,hqz,hrz,hsz]
  ring

omit [T2Space X] [T2Space B] in
/-- The square and cube lifts form independent surface coordinates at a ramification point. -/
theorem square_cube_differential_injective (h : IsCurveNormalization E S i)
    (e : E ≃L[ℂ] ℂ × ℂ) (b : B)
    (hz : mfderiv 𝓘(ℂ) 𝓘(ℂ,E) i b = 0)
    {f g : X → ℂ} (hf : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ f (i b))
    (hg : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ g (i b)) (hf0 : f (i b) = 0) (hg0 : g (i b) = 0)
    (hef : f ∘ i =ᶠ[𝓝 b] fun z ↦ curveParameter b z ^ 2)
    (heg : g ∘ i =ᶠ[𝓝 b] fun z ↦ curveParameter b z ^ 3) :
    Injective ((modelDifferential E ℂ f (i b)).prod (modelDifferential E ℂ g (i b))) := by
  classical
  let P := (modelDifferential E ℂ f (i b)).prod (modelDifferential E ℂ g (i b))
  by_contra hn
  have hdim : finrank ℂ E = finrank ℂ (ℂ × ℂ) := e.toLinearEquiv.finrank_eq
  have hns : ¬ Surjective P := fun hs ↦ hn ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mpr hs)
  have hr : LinearMap.range P < ⊤ := lt_top_iff_ne_top.mpr (fun he ↦ hns (LinearMap.range_eq_top.mp he))
  obtain ⟨ℓ,hℓ,hker⟩ := (LinearMap.range P).exists_le_ker_of_lt_top hr
  let L : (ℂ × ℂ) →L[ℂ] ℂ := ℓ.toContinuousLinearMap
  let a := L (1,0)
  let c := L (0,1)
  have hL (u v : ℂ) : L (u,v) = u * a + v * c := by
    have he : (u,v) = u • (1,0) + v • (0,1) := by ext <;> simp
    rw [he,map_add,map_smul,map_smul]
    simp [a,c,smul_eq_mul]
  let F : X → ℂ := L ∘ fun z ↦ (f z,g z)
  have hF : ContMDiffAt 𝓘(ℂ,E) 𝓘(ℂ) ∞ F (i b) := L.contMDiff.contMDiffAt.comp _ (hf.prodMk_space hg)
  have hF0 : F (i b) = 0 := by
    change L (f (i b),g (i b)) = 0
    rw [hf0,hg0]
    exact map_zero L
  have hDF : modelDifferential E ℂ F (i b) = 0 := by
    apply LinearMap.ext
    intro v
    rw [modelDifferential_linear_comp L (hf.prodMk_space hg)]
    simp only [LinearMap.zero_apply]
    have hpv : modelDifferential E (ℂ × ℂ) (fun z ↦ (f z,g z)) (i b) v = P v := by
      apply Prod.ext
      · have hh := modelDifferential_linear_comp (ContinuousLinearMap.fst ℂ ℂ ℂ) (hf.prodMk_space hg) v
        simpa [P,Function.comp_def] using hh.symm
      · have hh := modelDifferential_linear_comp (ContinuousLinearMap.snd ℂ ℂ ℂ) (hf.prodMk_space hg) v
        simpa [P,Function.comp_def] using hh.symm
    rw [hpv]
    change ℓ (P v) = 0
    exact hker ⟨v,rfl⟩
  obtain ⟨q,hq,hqeq⟩ := h.pullback_parameter_four_dvd e b hz hF hF0 hDF
  have heq : ∀ᶠ z in 𝓝 b, a * curveParameter b z ^ 2 + c * curveParameter b z ^ 3 =
      curveParameter b z ^ 4 * q z := by
    filter_upwards [hef,heg,hqeq] with z hfe hge hqe
    change f (i z) = _ at hfe
    change g (i z) = _ at hge
    change L (f (i z),g (i z)) = _ at hqe
    rw [hL,hfe,hge] at hqe
    simpa [mul_comm] using hqe
  obtain ⟨ha,hc⟩ := parameter_square_cube_coefficients b a c hq heq
  apply hℓ
  apply LinearMap.ext
  rintro ⟨u,v⟩
  change L (u,v) = 0
  simp [hL,ha,hc]

/-- At a one-branch defect-one point, square and cube lifts form local surface coordinates. -/
theorem exists_square_cube_coordinates_of_one_branch (h : IsCurveNormalization E S i)
    (d : finrank ℂ E = 2) (ha : IsAnalyticHypersurface E S)
    (x : X) (hd : h.delta x = 1) (hc : Nat.card ↥(i ⁻¹' {x}) = 1)
    (b : B) (hb : i b = x) :
    ∃ f g : X → ℂ,
      IsLocalDiffeomorphAt 𝓘(ℂ,E) 𝓘(ℂ,ℂ × ℂ) ∞ (fun z ↦ (f z,g z)) x ∧
      f x = 0 ∧ g x = 0 ∧
      ∀ c, i c = x →
        (f ∘ i =ᶠ[𝓝 c] fun z ↦ curveParameter c z ^ 2) ∧
        (g ∘ i =ᶠ[𝓝 c] fun z ↦ curveParameter c z ^ 3) := by
  subst x
  let e : E ≃L[ℂ] ℂ × ℂ := ContinuousLinearEquiv.ofFinrankEq (by simp [finrank_prod,d])
  obtain ⟨f,g,hf,hg,hf0,hg0,he⟩ := h.lift_parameter_square_cube_of_delta_one d ha (i b) hd
  have hz := h.mfderiv_eq_zero_of_one_branch d ha (i b) hd hc b rfl
  have hinj := h.square_cube_differential_injective e b hz hf hg hf0 hg0 (he b rfl).1 (he b rfl).2
  exact ⟨f,g,isLocalDiffeomorphAt_of_injective_pair e hf hg hinj,hf0,hg0,he⟩

end IsCurveNormalization
end ComplexGeometry
