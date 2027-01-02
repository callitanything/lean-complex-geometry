module

public import ComplexGeometry.LineBundle.Section.OnSubset.Basic
import ComplexGeometry.AnalyticSet.Extremum.ConstantOnHypersurface
public import ComplexGeometry.LineBundle.Root.Local
import ComplexGeometry.LineBundle.Root.Action
public import ComplexGeometry.AnalyticSet.Hypersurface.Basic
import ComplexGeometry.LineBundle.Section.Ratio

/-!
# Divisibility detected by the root cover over a compact hypersurface
-/

@[expose] public noncomputable section

open Function Filter Set TopologicalSpace IsManifold
open scoped ContDiff Manifold Topology

namespace ComplexGeometry

open LineCocycle

variable {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [TopologicalSpace X] [ChartedSpace E X] {Z : Set X}
  {ι : Type} {L : LineCocycle E X ι}
  [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ,E) ∞ X]
  {n : ℕ} (s : (L.power n).sections) (hn : 0 < n) (hs : ∀ x, s.val x ≠ 0)

namespace LineCocycle.Root

/-- A nonzero value at one point suffices. The base need not be compact. -/
theorem dvd_of_isSectionAlong
    (hz : IsAnalyticHypersurface E {r : L.Root s hn hs | r.base ∈ Z})
    (hk : IsCompact {r : L.Root s hn hs | r.base ∈ Z})
    (hc : IsConnected {r : L.Root s hn hs | r.base ∈ Z})
    {k : ℕ} {w : X → ℂ} (hw : (L.power k).IsSectionAlong Z w)
    (h : ∃ x ∈ Z, w x ≠ 0) : n ∣ k := by
  let p : L.Root s hn hs → X := base
  have hp : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,E) ∞ p := isLocalDiffeomorph_base.contMDiff
  let u : ((L.power k).pullback hp).sections := (L.pullback hp).powSection tautological k
  have hu (r : L.Root s hn hs) : u.val r ≠ 0 := pow_ne_zero k r.value_ne_zero
  have he := (hw.pullback hp).local_div (u := u) (fun r _ ↦ hu r)
  obtain ⟨x,hx,hx'⟩ := h
  obtain ⟨r,rfl⟩ := surjective_base (hn := hn) (hs := hs) x
  let := NeZero.mk hn.ne'
  let ζ := (Complex.isPrimitiveRoot_exp n hn.ne').toRootsOfUnity
  have hζ : IsPrimitiveRoot (ζ.val : ℂ) n := Complex.isPrimitiveRoot_exp n hn.ne'
  have ht := hz.eq_of_local_extension hk hc (fun r ↦ w (p r) / u.val r) he
    (x := r) (y := ζ • r) hx hx
  have eq := (div_eq_div_iff (hu r) (hu (ζ • r))).mp ht
  change w r.base * (ζ • r).value ^ k = w r.base * r.value ^ k at eq
  rw [value_smul,mul_pow] at eq
  apply hζ.dvd_of_pow_eq_one k
  exact mul_right_cancel₀ (pow_ne_zero k r.value_ne_zero)
    ((mul_left_cancel₀ hx' eq).trans (one_mul _).symm)

end LineCocycle.Root

end ComplexGeometry
