module

public import ComplexGeometry.LineBundle.Curvature.Closedness
public import ComplexGeometry.Surface.Period.Pointwise.Cutoff
import ComplexGeometry.LineBundle.Curvature.Logarithm
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Choose.Multinomial

/-!
# Primitives where a section does not vanish
-/

@[expose] public noncomputable section

open TopologicalSpace ComplexGeometry Complex Filter Function Set TauCeti ContinuousAlternatingMap
open scoped Topology ContDiff Manifold TauCeti.ComplexManifold
open ComplexGeometry.SurfaceAnalysis.Pointwise ComplexGeometry.SurfaceAnalysis.Potentials
namespace ComplexGeometry.SurfaceAnalysis.Curvature
set_option maxHeartbeats 970000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option Elab.async false

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [FiniteDimensional ℂ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "R" => 𝓘(ℝ,E)
local notation "C" => 𝓘(ℂ,E)
local notation "D" => 𝓘(ℝ,ℂ)
local notation "J" => 𝓘(ℂ)

variable {x : M}

variable {ι : Type*} {L : LineCocycle E M ι} (a : Weight L)
variable [T2Space M]

variable {U : Set M}

structure IsUnitOn (L : LineCocycle E M ι) (U : Set M) (s : M → ℂ) : Prop where
  nonzero : ∀ y ∈ U, s y ≠ 0
  smooth : ∀ i y, y ∈ U → y ∈ L.domain i → ContMDiffAt R D ∞ (L.coeff s i) y

variable {s : M → ℂ} (hU : IsOpen U) (hs : IsUnitOn L U s)

def TrivLog (L : LineCocycle E M ι) (s : M → ℂ) (i : ι) (z : M → ℂ) (x : M) : Prop :=
  x ∈ L.domain i ∧ ∀ᶠ y in 𝓝 x, ContMDiffAt R D ∞ z y ∧ Complex.exp (z y) = L.coeff s i y

variable {i j : ι} {z w : M → ℂ}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] [T2Space M] in
theorem TrivLog.near (h : TrivLog L s i z x) :
    ∀ᶠ y in 𝓝 x, TrivLog L s i z y :=
  ((L.domain i).isOpen.eventually_mem h.1).and h.2.eventually_nhds

omit [T2Space M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
include hU hs in
theorem has_trivLog (hx : x ∈ U) : ∃ z, TrivLog L s (L.indexAt x) z x := by
  have hi := L.mem_domain x
  obtain ⟨z,hz⟩ := branch (k:=L.coeff s (L.indexAt x)) (x:=x)
    (((hU.eventually_mem hx).and ((L.domain _).isOpen.eventually_mem hi)).mono
      fun y hy ↦ hs.smooth _ y hy.1 hy.2) (by rw [L.coeff_indexAt];exact hs.nonzero x hx)
  exact ⟨z,hi,hz⟩

omit [T2Space M] [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
theorem TrivLog.agree (hz : TrivLog L s i z x) (hw : TrivLog L s j w x) :
    defect E (gauge (a.u j) w) x = defect E (gauge (a.u i) z) x := by
  have hn := ((L.domain i).isOpen.eventually_mem hz.1).and ((L.domain j).isOpen.eventually_mem hw.1)
  refine defect_change hz.2.self_of_nhds.1 hw.2.self_of_nhds.1
    (factor_smooth L hz.1 hw.1) ?_ (a.smooth i x hz.1) (a.smooth j x hw.1)
    (hn.mono fun t ht ↦ a.glue _ _ t ht.1 ht.2)
  filter_upwards [hz.2,hw.2,hn] with y hy hy' hm
  rw [hy.2,hy'.2,L.coeff_change s hm.1 hm.2]

theorem TrivLog.primitive (hz : TrivLog L s i z x) :
    ∃ η : SmoothForm R M ℝ 1,
      ∀ᶠ y in 𝓝 x, (∀ v : E, η.val y ![v] = defect E (gauge (a.u i) z) y v) ∧
        mextDeriv η.val y = a.form.val y := by
  obtain ⟨η,hη⟩ := gauge_local (a.smooth_near hz.1) (hz.2.mono fun y hy ↦ hy.1)
  refine ⟨η,?_⟩
  filter_upwards [hη,hz.near] with y hy h
  exact ⟨hy.1,hy.2.trans (a.form_apply h.1).symm⟩

include hU hs in
theorem primitive_of_unit : HasPrimitive a.form U := by
  classical
  choose z hz using (fun y : U ↦ has_trivLog hU hs y.property)
  choose η hη using (fun y : U ↦ (hz y).primitive a)
  let α : RoughForm R M ℝ 1 := fun y ↦ if h : y ∈ U then (η ⟨y,h⟩).val y else 0
  refine ⟨α,?_⟩
  intro x hx
  let t : U := ⟨x,hx⟩
  refine ⟨η t,?_,(hη t).self_of_nhds.2⟩
  filter_upwards [hU.eventually_mem hx, (hz t).near,hη t] with y hy h h'
  simp only [α,dite_eq_left hy]
  ext v
  have ht : v = ![v 0] := by funext k; fin_cases k; rfl
  rw [ht,(hη ⟨y,hy⟩).self_of_nhds.1,h'.1,TrivLog.agree a h (hz ⟨y,hy⟩)]

end ComplexGeometry.SurfaceAnalysis.Curvature
