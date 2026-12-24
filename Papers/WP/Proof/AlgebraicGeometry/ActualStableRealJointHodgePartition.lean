import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointHodgeCutoff

/-! A finite partition indexed by the genuine comparison sheets near a source point. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter
open scoped Topology ContDiff

namespace WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover

open StableReal ComplexEtale ComplexEtale.Pieces

local notation "st" => Newton.stable
local notation "d" => WP.dimension 4 0
local notation "P" => Joint.domains st
local notation "R₀" => Joint.comparisons st
local notation "Idx" => Index (families st)

variable (U : FramedCover) (i : Idx) (z : (P i).coordinates.domain)

abbrev piece (k : Fin U.n) := U.cover.normalized (R₀) k
abbrev FibreAt (k : Fin U.n) := Branches (R₀) i (U.piece k) z.val
abbrev Sheets := Σ k : Fin U.n, U.FibreAt i z k

abbrev localFintype (k : Fin U.n) : Fintype (U.FibreAt i z k) :=
  let _ := fibre_finite (R₀) z.property (U.piece k).compact (U.piece k).inside
  Fintype.ofFinite _

abbrev sheetsFintype : Fintype (U.Sheets i z) :=
  let _ := U.localFintype i z
  inferInstanceAs (Fintype (Σ k : Fin U.n, U.FibreAt i z k))

def position (a : U.Sheets i z) : Model d → Model d :=
  (germ z.property (U.piece a.1).inside a.2).arrow

def weight (a : U.Sheets i z) (v : Model d) : ℝ :=
  (U.piece a.1).weight (U.position i z a v)

theorem weight_smooth (a : U.Sheets i z) : ContDiffAt ℝ ∞ (U.weight i z a) z.val :=
  (U.piece a.1).smooth.contDiffAt.comp z.val
    (((germ z.property (U.piece a.1).inside a.2).analytic.restrictScalars (𝕜 := ℝ)).contDiffAt)

theorem mass_local (k : Fin U.n) :
    let _ := U.localFintype i z k
    ∀ᶠ v in 𝓝 z.val, mass (R₀) (U.piece k) i v =
      ∑ a : U.FibreAt i z k, U.weight i z ⟨k,a⟩ v := by
  let _ := U.localFintype i z k
  let c := U.piece k
  filter_upwards [trace_local (R := R₀) z.property c.compact c.inside
    (fun p => c.weight p.1) (fun _ => c.supported _)] with v hv
  rw [finsum_eq_sum_of_fintype] at hv
  exact hv

/-- All isomorphisms are counted, including distinct automorphisms of a single curve. -/
theorem partition :
    let _ := U.sheetsFintype i z
    ∀ᶠ v in 𝓝 z.val, ∑ a : U.Sheets i z, U.weight i z a v = 1 := by
  let _ := U.localFintype i z
  have he : ∀ᶠ v in 𝓝 z.val, ∀ k, mass (R₀) (U.piece k) i v =
      ∑ a : U.FibreAt i z k, U.weight i z ⟨k,a⟩ v :=
    eventually_all.mpr (U.mass_local i z)
  filter_upwards [he,(P i).coordinates.isOpen.mem_nhds z.property] with v h hv
  rw [Fintype.sum_sigma]
  exact (Finset.sum_congr rfl fun k _ => (h k).symm).trans (U.cover.partition (R₀) hv)

theorem differential_sum :
    let _ := U.sheetsFintype i z
    ∑ a : U.Sheets i z, fderiv ℝ (U.weight i z a) z.val = 0 := by
  let _ := U.sheetsFintype i z
  have he : (fun v => ∑ a : U.Sheets i z, U.weight i z a v) =ᶠ[𝓝 z.val] fun _ => (1 : ℝ) :=
    U.partition i z
  dsimp only
  rw [← fderiv_fun_sum (A := U.weight i z) (u := Finset.univ)
    (fun a _ => (U.weight_smooth i z a).differentiableAt (by simp)),he.fderiv_eq]
  simp

end WP.AlgebraicGeometry.MarkedCurves.Hodge.Character.Atlas.FramedCover
