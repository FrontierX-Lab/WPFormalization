import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointComparison
import Papers.WP.Proof.Intersection.CriticalHomogeneity
import Papers.WP.Proof.Intersection.ProfileMonotone
import Papers.WP.Proof.Marked.CriticalAnchor
import Papers.WP.Proof.Marked.CuspAll
import Papers.WP.Proof.Marked.CuspRefinement
import Papers.WP.Proof.Marked.FirstDegreeChildren
import Papers.WP.Proof.Marked.FirstDegreeProof
import Papers.WP.Proof.Marked.GrowthBounds
import Papers.WP.Proof.Marked.IteratedRatios
import Papers.WP.Proof.Marked.LogGrowth
import Papers.WP.Proof.Marked.RatioBounds
import Papers.WP.Proof.Marked.SeparatingProof
import Papers.WP.Proof.Marked.SingleMarkingProfile
import Papers.WP.Proof.Marked.SmallSeparating
import Papers.WP.Proof.Statements.AbsolutePrefactor
import Papers.WP.Proof.Statements.FirstDegree
import Papers.WP.Proof.Statements.Marked
import Papers.WP.Proof.Statements.MarkedCusp
import Papers.WP.Proof.Statements.MarkedExtensions
import Papers.WP.Proof.Statements.MarkedGenus
import Papers.WP.Proof.Statements.MarkedRatios
import Papers.WP.Proof.Statements.MarkedSeparating
import Papers.WP.Proof.Statements.QuadraticProfile
import Papers.WP.Proof.Volumes.GrowingBoundaryTheorem

/-! Marked ratios and the leading term for the geometric descendant theory.
All amplitudes, profiles, cusp coefficients and length variables come from
the same realization defined in ActualStableRealJointCubicCloseGeometry. -/

noncomputable section
set_option autoImplicit false
open Set Filter
open scoped Topology

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic

theorem joint_W_uniform_log_growth (p : ℕ) (hp : 1 ≤ p) :
    ∀ ε : ℝ, 0 < ε → ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ Y ∈ Icc (0 : ℝ) y₀,
      |Real.log (W jointTheory g p Y) - Real.log (Real.Gamma (complexity g p)) +
        (complexity g p : ℝ) * Real.log (A Y)| ≤ ε * (g : ℝ) := by
  exact WP.W_uniform_log_growth jointTheory p hp

theorem joint_W_uniform_exponential_factorial (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ, Stable g p →
    ∀ Y ∈ Icc (0:ℝ) y₀, W jointTheory g p Y ≤ C^(g+1)*((2*g+p).factorial:ℝ) := by
  exact WP.W_uniform_exponential_factorial jointTheory p

theorem joint_shifted_dilaton (g p : ℕ) (hst : Stable g p)
    (Y : ℝ) (hY : Y ∈ Set.Ico 0 y₀) :
    (complexity g p : ℝ) * normalized jointTheory g (List.replicate p 0) Y =
      ∑ d ∈ Finset.range (dimension g (p+1)+1),
        if 1 ≤ d then
          dilatonCoeff Y d * normalized jointTheory g (d :: List.replicate p 0) Y else 0 := by
  exact WP.shifted_dilaton jointTheory g p hst Y hY

theorem joint_canonical_shifted_dilaton_closed (g p : ℕ)
    (hs : Stable g p) (Y : ℝ) (hY : Y ∈ Icc 0 y₀) :
    (complexity g p:ℝ) * normalized jointTheory g (List.replicate p 0) Y =
      ∑ d ∈ Finset.range (dimension g (p+1)+1),
        canonicalDilatonCoefficient Y d * normalized jointTheory g (d::List.replicate p 0) Y := by
  exact WP.canonical_shifted_dilaton_closed jointTheory g p hs Y hY

theorem joint_profile_monotone (g : ℕ) (d : List ℕ) (hst : Stable g d.length)
    (i : ℕ) (hi : i < d.length) (Y : ℝ) (hY : Y ∈ Set.Icc 0 y₀) :
    normalized jointTheory g (d.set i (d[i]!+1)) Y ≤ normalized jointTheory g d Y ∧
    0 ≤ profile jointTheory g d Y ∧ profile jointTheory g d Y ≤ 1 := by
  exact WP.profile_monotone jointTheory g d hst i hi Y hY

theorem joint_normalized_set_raise_le (g : ℕ) (d : List ℕ)
    (hs : Stable g d.length) (i : ℕ) (hi : i < d.length)
    (Y : ℝ) (hY : Y ∈ Icc 0 y₀) :
    normalized jointTheory g (d.set i (d[i]!+1)) Y ≤ normalized jointTheory g d Y := by
  exact WP.normalized_set_raise_le jointTheory g d hs i hi Y hY

theorem joint_normalized_profile_bounds (g : ℕ) (d : List ℕ)
    (hs : Stable g d.length) (hn : 1 ≤ d.length) (Y : ℝ) (hY : Y ∈ Icc 0 y₀) :
    0 ≤ normalized jointTheory g d Y / normalized jointTheory g (List.replicate d.length 0) Y ∧
    normalized jointTheory g d Y / normalized jointTheory g (List.replicate d.length 0) Y ≤ 1 := by
  exact WP.normalized_profile_bounds jointTheory g d hs hn Y hY

theorem joint_normalized_adjacent_degree_difference (g p : ℕ) (d : List ℕ)
    (Y : ℝ) (hY : Y ∈ Icc 0 y₀) (hh : 2 ≤ complexity g (d.length + 1))
    (hd : (p::d).sum ≤ dimension g (d.length + 1)) :
    normalized jointTheory g (p::d) Y - normalized jointTheory g ((p+1)::d) Y =
      ∑ l ∈ Finset.range (deficit g (p::d)+1), WP.weight Y l *
        normalizedChildren jointTheory g (p+l) (d.map Int.ofNat) Y := by
  exact WP.normalized_adjacent_degree_difference jointTheory g p d Y hY hh hd

theorem joint_normalized_cons_raise_le (g p : ℕ) (d : List ℕ)
    (hs : Stable g (d.length + 1)) (Y : ℝ) (hY : Y ∈ Icc 0 y₀) :
    normalized jointTheory g ((p+1)::d) Y ≤ normalized jointTheory g (p::d) Y := by
  exact WP.normalized_cons_raise_le jointTheory g p d hs Y hY

theorem joint_W_cusp_uniform_bound : ∃ C : ℝ, 0 < C ∧ ∀ g p : ℕ,
    Stable g p → ∀ Y ∈ Icc (0:ℝ) y₀,
      (complexity g p:ℝ) * W jointTheory g p Y ≤ C * W jointTheory g (p+1) Y := by
  obtain ⟨C,hC,h⟩ := W_cusp_uniform_bound
  exact ⟨C,hC,h jointTheory⟩

theorem joint_separating_estimates (p : ℕ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ Y ∈ Set.Icc 0 y₀,
      |separatingS jointTheory g p Y| ≤ C/(g : ℝ)^2 ∧ |separatingT jointTheory g p Y| ≤ C/g := by
  exact WP.separating_estimates jointTheory p hp

theorem joint_separating_S_all_markings (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ Y ∈ Set.Icc 0 y₀,
      |separatingS jointTheory g p Y| ≤ C/(complexity g p : ℝ)^2 := by
  exact WP.separating_S_all_markings jointTheory p hp

theorem joint_separating_T_two_markings :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ Y ∈ Set.Icc 0 y₀,
      |separatingT jointTheory g 2 Y| ≤ C/(g : ℝ)^2 := by
  exact WP.separating_T_two_markings jointTheory

theorem joint_W_small_genus_ratio_uniform : ∃ C : ℝ, 0 < C ∧
   ∀ g p j s : ℕ, 2 ≤ g → 2 ≤ p → 2*j ≤ g → s < p →
    ∀ Y ∈ Icc (0:ℝ) y₀,
      W jointTheory (g-j) (p-s) Y / W jointTheory g p Y ≤ (C/(g:ℝ))^(2*j+s) := by
  obtain ⟨C,hC,h⟩ := W_small_genus_ratio_uniform
  exact ⟨C,hC,h jointTheory⟩

theorem joint_markedSplitSmallPositive_bound (p c : ℕ) (hp : 2 ≤ p)
    (hc : c = 1 ∨ c = 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 2 ≤ N ∧ ∀ g ≥ N*(p+5), ∀ Y ∈ Icc (0:ℝ) y₀,
      markedSplitSmallPositive jointTheory g p c N Y ≤ C/(g:ℝ)^2 := by
  exact WP.markedSplitSmallPositive_bound jointTheory p c hp hc

theorem joint_markedSplit_genus_zero_bound (p c : ℕ) (hp : 2 ≤ p)
    (hc : c = 1 ∨ c = 2) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, 2 ≤ G ∧ ∀ g ≥ G, ∀ Y ∈ Icc (0:ℝ) y₀,
      (∑ s ∈ Finset.range (p-c+1), markedSplitTerm jointTheory g p c 0 s Y) ≤ C/(g:ℝ)^(3-c) := by
  exact WP.markedSplit_genus_zero_bound jointTheory p c hp hc

theorem joint_quadratic_profile (p : ℕ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ, 1 ≤ g → ∀ d : List ℕ, d.length = p →
    ∀ Y ∈ Set.Icc 0 y₀, 0 ≤ 1-profile jointTheory g d Y ∧
      1-profile jointTheory g d Y ≤ C*(d.sum : ℝ)*(d.sum+1)/g := by
  exact WP.quadratic_profile jointTheory p hp

theorem joint_quadratic_profile_all_markings (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ g : ℕ, 1 ≤ g → ∀ d : List ℕ, d.length = p →
    ∀ Y ∈ Set.Icc 0 y₀, 0 ≤ 1-profile jointTheory g d Y ∧
      1-profile jointTheory g d Y ≤ C*(d.sum : ℝ)*(d.sum+1)/g := by
  exact WP.quadratic_profile_all_markings jointTheory p hp

theorem joint_marked_cusp (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ Y ∈ Set.Icc 0 y₀,
      |(complexity g p : ℝ)*W jointTheory g p Y/W jointTheory g (p+1) Y - A Y| ≤ C/g := by
  exact WP.marked_cusp jointTheory p hp

theorem joint_marked_cusp_all (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ Y ∈ Set.Icc 0 y₀,
      |(complexity g p : ℝ)*W jointTheory g p Y/W jointTheory g (p+1) Y - A Y| ≤ C/g := by
  exact WP.marked_cusp_all jointTheory p

theorem joint_quadratic_profile_one : ∃ C : ℝ, 0<C ∧
    ∀ g : ℕ, 1 ≤ g → ∀ d : List ℕ, d.length=1 → ∀ Y ∈ Icc (0:ℝ) y₀,
      0 ≤ 1-profile jointTheory g d Y ∧
      1-profile jointTheory g d Y ≤ C*(d.sum:ℝ)*(d.sum+1)/(g:ℝ) := by
  exact WP.quadratic_profile_one_proof jointTheory

theorem joint_separatingS_one_T_uniform : ∃ C : ℝ, 0<C ∧ ∃ G : ℕ,
    ∀ g ≥ G, ∀ Y ∈ Icc (0:ℝ) y₀,
      separatingS jointTheory g 1 Y ≤ C*separatingT jointTheory g 2 Y := by
  exact WP.separatingS_one_T_uniform jointTheory

theorem joint_separatingS_one_quadratic_uniform : ∃ C : ℝ, 0<C ∧ ∃ G : ℕ,
    ∀ g ≥ G, ∀ Y ∈ Icc (0:ℝ) y₀, |separatingS jointTheory g 1 Y| ≤ C/(g:ℝ)^2 := by
  exact WP.separatingS_one_quadratic_uniform jointTheory

theorem joint_marked_cusp_zero :
    ∃ C : ℝ, 0<C ∧ ∃ G : ℕ, ∀ g≥G, ∀ Y ∈ Icc (0:ℝ) y₀,
      |(complexity g 0 : ℝ)*W jointTheory g 0 Y/W jointTheory g 1 Y-A Y|≤C/g := by
  exact WP.marked_cusp_zero_proof jointTheory

theorem joint_marked_genus (p : ℕ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ Y ∈ Set.Icc 0 y₀,
      |W jointTheory (g-1) (p+2) Y / W jointTheory g p Y - 1| ≤ C/g := by
  exact WP.marked_genus jointTheory p hp

theorem joint_marked_genus_all (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ Y ∈ Set.Icc 0 y₀,
      |W jointTheory (g-1) (p+2) Y / W jointTheory g p Y - 1| ≤ C/g := by
  exact WP.marked_genus_all jointTheory p

theorem joint_marked_ratios :
    (∀ p : ℕ, 1 ≤ p → ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀,
      ∀ Y ∈ Set.Ico 0 y₀,
        |XR Y*markedF jointTheory g (p+1) (XR Y)/markedF jointTheory g p (XR Y) -
          (complexity g p : ℝ)*Psi (XR Y)| ≤ C*Psi (XR Y)) ∧
    (∀ p : ℕ, ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ Y ∈ Set.Ico 0 y₀,
      |markedF jointTheory (g-1) (p+2) (XR Y)/(4*r Y*markedF jointTheory g p (XR Y))-1| ≤ C/g) := by
  exact WP.marked_ratios jointTheory

theorem joint_absolute_prefactor (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ Y ∈ Set.Ico 0 y₀,
      |Real.pi*markedF jointTheory g p (XR Y)/markedModel g p Y-1| ≤ C*Real.log (g+1)/g := by
  exact WP.absolute_prefactor jointTheory p hp

theorem joint_first_degree (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ d : List ℕ, d.length = p →
    (d.sum : ℝ) ≤ Real.rpow (complexity g p) (1/4 : ℝ) →
    ∀ Y ∈ Set.Icc 0 y₀,
      |profile jointTheory g d Y - (1-degreeCorrection d Y/complexity g p)| ≤
        C*(d.sum+1 : ℝ)^4/(complexity g p : ℝ)^2 := by
  exact WP.first_degree jointTheory p hp

theorem joint_first_degree_all_degrees (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀, ∀ d : List ℕ, d.length = p →
    ∀ Y ∈ Set.Icc 0 y₀,
      |profile jointTheory g d Y - (1-degreeCorrection d Y/complexity g p)| ≤
        C*(d.sum+1 : ℝ)^4/(complexity g p : ℝ)^2 := by
  exact WP.first_degree_all_degrees jointTheory p hp

theorem joint_first_degree_adjacent_small (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ, 0<C ∧ ∃ G : ℕ, ∀ g ≥ G, ∀ t : ℕ, ∀ d : List ℕ, (t::d).length=p →
      (((t::d).sum:ℝ) ≤ (complexity g p:ℝ)/2) → ∀ Y ∈ Icc (0:ℝ) y₀,
      |(profile jointTheory g (t::d) Y-profile jointTheory g ((t+1)::d) Y)-
        (degreeCorrection ((t+1)::d) Y-degreeCorrection (t::d) Y)/(complexity g p:ℝ)| ≤
      C*(((t::d).sum:ℝ)+1)^3/(complexity g p:ℝ)^2 := by
  exact WP.first_degree_adjacent_small jointTheory p hp

theorem joint_normalizedChildren_separating_bound (g t l : ℕ) (d : List ℕ)
    (hg : 2 ≤ g) (Y : ℝ) (hY : Y ∈ Icc 0 y₀) :
    0 ≤ (1/2:ℝ)*(4:ℝ)^g*
      (∑ u ∈ Finset.range (t+l-1), ∑ j ∈ Finset.range (g+1),
        ∑ I ∈ (Finset.range d.length).powerset,
          normInt jointTheory j ((u:ℤ)::selected (d.map Int.ofNat) I) Y *
          normInt jointTheory (g-j) (((t:ℤ)+l-2-u) ::
            selected (d.map Int.ofNat) ((Finset.range d.length) \ I)) Y)/
      W jointTheory g (d.length + 1) Y ∧
    (1/2:ℝ)*(4:ℝ)^g*
      (∑ u ∈ Finset.range (t+l-1), ∑ j ∈ Finset.range (g+1),
        ∑ I ∈ (Finset.range d.length).powerset,
          normInt jointTheory j ((u:ℤ)::selected (d.map Int.ofNat) I) Y *
          normInt jointTheory (g-j) (((t:ℤ)+l-2-u) ::
            selected (d.map Int.ofNat) ((Finset.range d.length) \ I)) Y)/
      W jointTheory g (d.length + 1) Y ≤
        ((t+l+1:ℕ):ℝ)/2*separatingS jointTheory g (d.length + 1) Y := by
  exact WP.normalizedChildren_separating_bound jointTheory g t l d hg Y hY

theorem joint_refined_cusp (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g ≥ G, ∀ Y ∈ Set.Icc (0 : ℝ) y₀,
      |(complexity g p : ℝ)*W jointTheory g p Y/W jointTheory g (p+1) Y-
        A Y*(1-dilatonBeta p Y/(complexity g p : ℝ))| ≤ C/(complexity g p : ℝ)^2 := by
  exact WP.refined_cusp_proof jointTheory p

theorem joint_endpoint_pure_limit (p : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀,
      |pureC jointTheory g (List.replicate p 0 ++ List.replicate (dimension g p) 2)-1/Real.pi| ≤
        C/g := by
  exact WP.endpoint_pure_limit jointTheory p

theorem joint_endpoint_string (g p : ℕ) (hg : 2 ≤ g) :
    let m := dimension g p
    pureC jointTheory g (List.replicate p 0 ++ List.replicate m 2) =
      (∏ i ∈ Finset.range p, 5*((m : ℝ)-i) /
        (3*(2*(g : ℝ)-3+p+m-2*i))) * pureC jointTheory g (List.replicate (3*g-3) 2) := by
  exact WP.endpoint_string jointTheory g p hg

theorem joint_endpoint_ratio (g p : ℕ) (hg : 2 ≤ g) :
    ratio jointTheory g (List.replicate p 0) y₀ =
      pureC jointTheory g (List.replicate p 0 ++ List.replicate (dimension g p) 2) := by
  exact WP.endpoint_ratio jointTheory g p hg

theorem joint_marked_prefactor_critical_relative (p : ℕ) (hp : 1 ≤ p) :
    ∃ C : ℝ,0<C ∧ ∃ G : ℕ, ∀ g≥G, ∀ Y∈Ico (0:ℝ) y₀,
      y₀-Y≤1/(complexity g p:ℝ)^2 →
      |Real.pi*markedF jointTheory g p (XR Y)/markedModel g p Y-1|≤C/g := by
  exact WP.marked_prefactor_critical_relative jointTheory p hp

theorem joint_normalized_critical_neighborhood_comparison :
    ∃ C δ₀ : ℝ,0<C ∧ 0<δ₀ ∧ ∀ g : ℕ, ∀ d : List ℕ,
      1≤d.length → ∀ Y∈Icc (0:ℝ) y₀,y₀-Y≤δ₀ →
      normalized jointTheory g d y₀≤normalized jointTheory g d Y ∧
      normalized jointTheory g d Y ≤
        (1+C*(y₀-Y))^(complexity g d.length)*normalized jointTheory g d y₀ := by
  obtain ⟨C,δ,hC,hδ,h⟩ := normalized_critical_neighborhood_comparison
  exact ⟨C,δ,hC,hδ,h jointTheory⟩

theorem joint_growing_boundary_factor
    (n : ℕ) (hn : 1 ≤ n) :
    (∃ C : ℝ, 0 < C ∧ ∀ g : ℕ, 1 ≤ g → ∀ L : Fin n → ℝ,
      (∀ i, 0 ≤ L i) →
      0 ≤ 1-External.wpVolume jointGeometry g n L /
        (External.cuspVolume jointGeometry g n *
          ∏ i, (if L i=0 then 1 else Real.sinh (L i/2)/(L i/2))) ∧
      1-External.wpVolume jointGeometry g n L /
        (External.cuspVolume jointGeometry g n *
          ∏ i, (if L i=0 then 1 else Real.sinh (L i/2)/(L i/2))) ≤
        C/g * ∑ i, (L i)^2) ∧
    (∀ L : ℕ → Fin n → ℝ, (∀ g i, 0 ≤ L g i) →
      (∀ i, Tendsto (fun g : ℕ => L g i/Real.sqrt g) atTop (𝓝 0)) →
      Tendsto (fun g : ℕ => External.wpVolume jointGeometry g n (L g) /
        (External.cuspVolume jointGeometry g n *
          ∏ i, (if L g i=0 then 1 else Real.sinh (L g i/2)/(L g i/2))))
        atTop (𝓝 1) ∧
      Tendsto (fun g : ℕ => External.wpVolume jointGeometry g n (L g) /
        (Real.sqrt (2/Real.pi)*(4*Real.pi^2)^(2*g+n-3)*
          Real.Gamma (2*(g:ℝ)+n-5/2) *
          ∏ i, (if L g i=0 then 1 else Real.sinh (L g i/2)/(L g i/2))))
        atTop (𝓝 1)) := by
  exact WP.growing_boundary_factor jointTheory jointGeometry n hn

theorem joint_separatingT_positive (p : ℕ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 0 < C ∧ ∃ G : ℕ, ∀ g ≥ G, ∀ Y ∈ Icc (0:ℝ) y₀,
      |separatingTPositive jointTheory g p Y| ≤ C/(g:ℝ)^2 :=
  separatingT_positive_estimate jointTheory p hp

/-- The uniform cusp bound after division by the positive successor amplitude. -/
theorem joint_cusp_bound_ratio :
    ∃ C : ℝ, 0 < C ∧ ∀ g p : ℕ, Stable g p → ∀ Y ∈ Icc (0:ℝ) y₀,
      W jointTheory g p Y / W jointTheory g (p+1) Y ≤ C / (complexity g p : ℝ) := by
  obtain ⟨C,hC,h⟩ := joint_W_cusp_uniform_bound
  refine ⟨C,hC,?_⟩
  intro g p hs Y hY
  have hh : 0 < (complexity g p : ℝ) := by
    exact_mod_cast (show 0 < complexity g p by unfold complexity; unfold Stable at hs; omega)
  have hw := W_pos jointTheory g (p+1) (by omega) (by unfold Stable at *; omega) Y hY
  exact (div_le_div_iff₀ hw hh).mpr (by rw [mul_comm]; exact h g p hs Y hY)

/-- The pure endpoint without any degree-zero prefix. -/
theorem joint_endpoint_twos :
    ∃ C : ℝ, 0 < C ∧ ∃ g₀ : ℕ, ∀ g ≥ g₀,
      |pureC jointTheory g (List.replicate (3*g-3) 2)-1/Real.pi| ≤
        C/g := by
  simpa only [dimension,Nat.add_zero,List.replicate_zero,List.nil_append] using
    joint_endpoint_pure_limit 0

/-- The quotient on the left of (7.16) is defined throughout the stable range. -/
theorem joint_zero_critical_ratio :
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ ∀ g p : ℕ, 1 ≤ p → Stable g p →
      ∀ Y ∈ Icc (0:ℝ) y₀, y₀-Y ≤ δ₀ →
        let u := fun y => normalized jointTheory g (List.replicate p 0) y
        1 ≤ u Y / u y₀ ∧ u Y / u y₀ ≤ (1+C*(y₀-Y))^(complexity g p) := by
  obtain ⟨C,δ,hC,hδ,h⟩ := joint_normalized_critical_neighborhood_comparison
  refine ⟨C,δ,hC,hδ,?_⟩
  intro g p hp hs Y hY hsmall
  have hcrit := normalized_pos_valid_nonempty jointTheory g (List.replicate p 0)
    (by simpa only [List.length_replicate] using hp)
    (by simpa only [List.length_replicate] using hs) (by simp) y₀ ⟨y₀_pos.le,le_rfl⟩
  obtain ⟨lo,hi⟩ := h g (List.replicate p 0) (by simpa using hp) Y hY hsmall
  exact ⟨(le_div_iff₀ hcrit).mpr (by simpa using lo),
    (div_le_iff₀ hcrit).mpr (by simpa only [List.length_replicate] using hi)⟩

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Sparse.Cubic
