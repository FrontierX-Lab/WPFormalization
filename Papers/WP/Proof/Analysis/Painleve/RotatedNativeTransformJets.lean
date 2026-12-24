import Papers.WP.Proof.Analysis.Painleve.RotatedNativeTransform

noncomputable section
namespace WP.Analysis.PainleveRotatedNative
open Complex Filter
open scoped Topology

variable {b : ℂ}

def nativeJet0 (x q u : ℂ) : ℂ := u/q^2-1+4/(25*x^2)
def nativeJet1 (x q u u₁ : ℂ) : ℂ := 4*q^2*u₁/(5*x)-2*u/(5*x*q^2)-8/(25*x^3)
def nativeJet2 (x q u u₁ u₂ : ℂ) : ℂ :=
  16*q^6*u₂/(25*x^2)-4*q^2*u₁/(5*x^2)+14*u/(25*x^2*q^2)+24/(25*x^4)

/-- The exact residual identity in both directions. It includes the original
392/625 coefficient and does not assume that either ODE already holds. -/
theorem native_jet_residual_factor (x q u u₁ u₂ : ℂ) (hx : x≠0) (hq : q≠0) :
    nativeJet2 x q u u₁ u₂+nativeJet1 x q u u₁/x-nativeJet0 x q u-
      (nativeJet0 x q u)^2/2-(392/625 : ℂ)/x^4=
      (16*q^6/(25*x^2))*(u₂-6*u^2+6*q^4)+
        (96*q^10/(25*x^2)-1/2)*((u/q^2)^2-1) := by
  unfold nativeJet0 nativeJet1 nativeJet2
  field_simp [hx,hq]
  ring

def nativeTransform1 (b : ℂ) (u : ℂ → ℂ) (x : ℂ) : ℂ :=
  nativeJet1 x ((fifthRoot b) x) (u ((fifthRoot b) x^4)) (deriv u ((fifthRoot b) x^4))

def nativeTransform2 (b : ℂ) (u : ℂ → ℂ) (x : ℂ) : ℂ :=
  nativeJet2 x ((fifthRoot b) x) (u ((fifthRoot b) x^4)) (deriv u ((fifthRoot b) x^4))
    (deriv (deriv u) ((fifthRoot b) x^4))

lemma nativeTransform_hasDerivAt (u : ℂ → ℂ)
    (x : ℂ) (hx0 : x≠0) (hx : (Complex.exp b*x)/(action:ℂ)∈Complex.slitPlane)
    (hu : AnalyticAt ℂ (u) ((fifthRoot b) x^4)) :
    HasDerivAt ((nativeTransform b) u) ((nativeTransform1 b) u x) x := by
  have hq := fifthRoot_hasDerivAt x hx0 hx
  have hq0 := fifthRoot_ne_zero (b:=b) x
  have hU := hu.differentiableAt.hasDerivAt.comp x (hq.pow 4)
  have hB := (hU.div (hq.pow 2) (pow_ne_zero 2 hq0)).sub_const 1
  have hC := (hasDerivAt_const x (4:ℂ)).div ((hasDerivAt_id x |>.pow 2).const_mul (25:ℂ))
    (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx0))
  apply (hB.add hC).congr_deriv
  unfold nativeTransform1 nativeJet1
  simp only [Pi.pow_apply,Function.comp_apply,id_eq]
  field_simp [hx0,hq0]
  ring

lemma nativeTransform1_hasDerivAt (u : ℂ → ℂ)
    (x : ℂ) (hx0 : x≠0) (hx : (Complex.exp b*x)/(action:ℂ)∈Complex.slitPlane)
    (hu : AnalyticAt ℂ (u) ((fifthRoot b) x^4)) :
    HasDerivAt ((nativeTransform1 b) u) ((nativeTransform2 b) u x) x := by
  have hq := fifthRoot_hasDerivAt x hx0 hx
  have hq0 := fifthRoot_ne_zero (b:=b) x
  have hU := hu.differentiableAt.hasDerivAt.comp x (hq.pow 4)
  have hU1 := hu.deriv.differentiableAt.hasDerivAt.comp x (hq.pow 4)
  have hA := (((hq.pow 2).const_mul (4:ℂ)).mul hU1).div
    ((hasDerivAt_id x).const_mul (5:ℂ)) (mul_ne_zero (by norm_num) hx0)
  have hB := (hU.const_mul (2:ℂ)).div
    (((hasDerivAt_id x).const_mul (5:ℂ)).mul (hq.pow 2))
    (mul_ne_zero (mul_ne_zero (by norm_num) hx0) (pow_ne_zero 2 hq0))
  have hC := (hasDerivAt_const x (8:ℂ)).div ((hasDerivAt_id x |>.pow 3).const_mul (25:ℂ))
    (mul_ne_zero (by norm_num) (pow_ne_zero 3 hx0))
  apply ((hA.sub hB).sub hC).congr_deriv
  unfold nativeTransform2 nativeJet2
  simp only [Pi.pow_apply,Pi.mul_apply,Function.comp_apply,id_eq]
  field_simp [hx0,hq0]
  ring

end WP.Analysis.PainleveRotatedNative
