import Mathlib

noncomputable section
set_option autoImplicit false
open scoped BigOperators
namespace WP.V5.FixedGenusProfiles

/-- The source fixed-genus loss has exactly the original equality case.
This is pure incidence arithmetic, with no desired graph estimate premise. -/
theorem fixed_genus_loss_bounds (h0 k sigma u0 v0 w c:ℕ)(hw:1≤w)
 (hPair:sigma≤k)(hConnected:u0+v0+w+c≤k-sigma+1):
 (5*(h0:ℝ)+3*((k:ℝ)-u0-c)-sigma-v0)/2≥
   (5/2:ℝ)*h0+v0+(3/2:ℝ)*((w:ℝ)-1)+sigma ∧
 0≤(5*(h0:ℝ)+3*((k:ℝ)-u0-c)-sigma-v0)/2 ∧
 ((5*(h0:ℝ)+3*((k:ℝ)-u0-c)-sigma-v0)/2=0 ↔
   h0=0 ∧ v0=0 ∧ w=1 ∧ sigma=0 ∧ k=u0+c):=by
 have hC:(u0:ℝ)+v0+w+c≤(k:ℝ)-sigma+1:=by
  exact_mod_cast hConnected
 have hwR:(1:ℝ)≤w:=by exact_mod_cast hw
 have hh0:0≤(h0:ℝ):=Nat.cast_nonneg _
 have hv0:0≤(v0:ℝ):=Nat.cast_nonneg _
 have hsigma:0≤(sigma:ℝ):=Nat.cast_nonneg _
 have hLower:(5/2:ℝ)*h0+v0+(3/2:ℝ)*((w:ℝ)-1)+sigma≤
  (5*(h0:ℝ)+3*((k:ℝ)-u0-c)-sigma-v0)/2:=by linarith
 have hNon:0≤(5*(h0:ℝ)+3*((k:ℝ)-u0-c)-sigma-v0)/2:=by linarith
 refine ⟨hLower,hNon,?_⟩
 constructor
 · intro hz
   have hh0R:(h0:ℝ)=0:=by linarith
   have hvR:(v0:ℝ)=0:=by linarith
   have hwR':(w:ℝ)=1:=by linarith
   have hsR:(sigma:ℝ)=0:=by linarith
   have hkR:(k:ℝ)=(u0:ℝ)+c:=by linarith
   exact ⟨by exact_mod_cast hh0R,by exact_mod_cast hvR,by exact_mod_cast hwR',
    by exact_mod_cast hsR,by exact_mod_cast hkR⟩
 · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
   push_cast
   ring

end WP.V5.FixedGenusProfiles
