import Papers.WP.Proof.Analysis.Painleve.FiniteIndexedDetour

noncomputable section
namespace WP.Analysis.HuYanDetour
open Complex Set

def physicalPiece (z₀ d : ℂ) (p : Piece) (t : ℝ) : ℂ := z₀+p.eval t*d

theorem physicalPiece_hasDerivAt (z₀ d : ℂ) (p : Piece) (t : ℝ) :
    HasDerivAt (physicalPiece z₀ d p) (p.velocity t*d) t :=
  ((p.hasDerivAt t).mul_const d).const_add z₀

theorem physicalPiece_continuous (z₀ d : ℂ) (p : Piece) :
    Continuous (physicalPiece z₀ d p) := by
  exact continuous_const.add (p.contDiff.continuous.mul continuous_const)

theorem physicalPiece_speed {d : ℂ} (hd : ‖d‖=1) (p : Piece) (t : ℝ) :
    ‖p.velocity t*d‖=p.cost := by rw [norm_mul,hd,mul_one,p.norm_velocity]

theorem physicalPiece_dist_center (z₀ : ℂ) {d : ℂ} (hd : ‖d‖=1)
    (p : Piece) (c t : ℝ) :
    dist (physicalPiece z₀ d p t) (z₀+(c : ℂ)*d)=‖p.eval t-(c : ℂ)‖ := by
  rw [physicalPiece,dist_eq_norm]
  have he : z₀+p.eval t*d-(z₀+(c : ℂ)*d)=(p.eval t-(c : ℂ))*d := by ring
  rw [he,norm_mul,hd,mul_one]

theorem physicalPiece_real_line (z₀ d : ℂ) (a b t : ℝ) :
    physicalPiece z₀ d (Piece.line (a : ℂ) (b : ℂ)) t=
      z₀+((a+t*(b-a) : ℝ) : ℂ)*d := by rw [physicalPiece,real_line_eval]

theorem real_line_parameter_in_Icc {a b L t : ℝ}
    (ha : a∈Icc (0 : ℝ) L) (hb : b∈Icc (0 : ℝ) L) (ht : t∈Icc (0 : ℝ) 1) :
    a+t*(b-a)∈Icc (0 : ℝ) L := by
  have h := (convex_Icc (0 : ℝ) L) ha hb (sub_nonneg.mpr ht.2) ht.1
    (show (1-t)+t=1 by ring)
  convert h using 1
  simp only [smul_eq_mul]
  ring

end WP.Analysis.HuYanDetour
