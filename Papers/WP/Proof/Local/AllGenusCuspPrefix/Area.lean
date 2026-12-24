import Papers.WP.Proof.Spectral.Huang.FirstMoment.SharpFirstMomentScalars
import Papers.WP.Proof.Spectral.Huang.Detector.AreaBounds

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.AllGenusCusp
open WP.V5.Spectral.DetectorProof

/-- The SAME actual-source area scalar is positive at every genus once
n>=3, including the sphere. -/
theorem surfaceArea_pos_cusp (g n:ℕ)(hn:3≤ n):0< surfaceArea g n:=by
 have hnR:(3:ℝ)≤ n:=by exact_mod_cast hn
 unfold surfaceArea
 exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (by linarith [Nat.cast_nonneg (α:=ℝ) g])

/-- The actual removed-area scalar satisfies its original two bounds at
EVERY genus. The ordinary height assumption and cusp prefix are explicit. -/
theorem removed_area_source_bound_cusp (g n:ℕ)(hn:3≤ n)(Y:ℝ)(hY:1≤ Y):
 0≤ surfaceArea g n-(n:ℝ)/Y ∧
 surfaceArea g n-(n:ℝ)/Y≤4*Real.pi*(g:ℝ)+2*Real.pi*(n:ℝ):=by
 have hnR:(3:ℝ)≤ n:=by exact_mod_cast hn
 have hY0:0< Y:=by linarith
 have hnd:(n:ℝ)/Y≤ n:=(div_le_iff₀ hY0).mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
 have hnd0:0≤(n:ℝ)/Y:=by positivity
 have hp:=Real.pi_gt_three
 have hgn:0≤4*Real.pi*(g:ℝ):=by positivity
 have hpn:=mul_nonneg (show 0≤2*Real.pi-1 by linarith)
  (show 0≤(n:ℝ)-3 by linarith)
 dsimp only [surfaceArea]
 constructor <;> nlinarith

/-- Cusp scaling bounds actual removed area by the source 6pi*n,
without a quotient n/g or a positive-genus assumption. -/
theorem removed_area_cusp_scale (g n:ℕ)(hn:3≤ n)(hgn:g≤ n)(Y:ℝ)(hY:1≤ Y):
 0≤ surfaceArea g n-(n:ℝ)/Y ∧surfaceArea g n-(n:ℝ)/Y≤6*Real.pi*(n:ℝ):=by
 have hh:=removed_area_source_bound_cusp g n hn Y hY
 have hgnR:(g:ℝ)≤ n:=by exact_mod_cast hgn
 exact ⟨hh.1,hh.2.trans (by nlinarith [mul_le_mul_of_nonneg_left hgnR (show 0≤4*Real.pi by positivity)])⟩

/-- The normalized constant's retained coefficient remains in [0,1]
on the SAME original truncation. -/
theorem constant_retained_mass_mem_cusp (g n:ℕ)(hn:3≤ n)(Y:ℝ)(hY:1≤ Y):
 1-(n:ℝ)/(surfaceArea g n*Y)∈Set.Icc (0:ℝ) 1:=by
 have hA:=surfaceArea_pos_cusp g n hn
 have hY0:0< Y:=by linarith
 have hr:=(removed_area_source_bound_cusp g n hn Y hY).1
 have hle:(n:ℝ)≤ surfaceArea g n*Y:=(div_le_iff₀ hY0).mp (by linarith:(n:ℝ)/Y≤ surfaceArea g n)
 have hfrac:=(div_le_one (mul_pos hA hY0)).mpr hle
 have hfrac0:0≤(n:ℝ)/(surfaceArea g n*Y):=by positivity
 constructor <;> linarith

end WP.V5.Spectral.AllGenusCusp
