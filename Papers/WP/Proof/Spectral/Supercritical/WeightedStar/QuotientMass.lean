import Mathlib

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSimpArgs false
namespace WP.V5.Spectral.SupercriticalStar
open Finset
variable {n:ℕ}

/-- Total physical vertex mass: root mass plus every retained leaf mass. -/
def totalMass (m0:ℝ)(m:Fin n→ℝ) : ℝ := m0+∑i,m i
/-- Retained leaf mass divided by total physical mass. -/
def leafFraction (m0:ℝ)(m:Fin n→ℝ) : ℝ := (∑i,m i)/totalMass m0 m
/-- The literal weighted star mass, including the root vertex. -/
def starMass (m0:ℝ)(m:Fin n→ℝ)(a:Option (Fin n)→ℝ) : ℝ :=
  m0*(a none)^2+∑i,m i*(a (some i))^2
/-- The literal collar-conductance energy, before quotienting by constants. -/
def starEnergy (κ:Fin n→ℝ)(a:Option (Fin n)→ℝ) : ℝ :=
  ∑i,κ i*(a (some i)-a none)^2

def leafMass (m:Fin n→ℝ)(z:Fin n→ℝ) : ℝ := ∑i,m i*(z i)^2
def leafMoment (m:Fin n→ℝ)(z:Fin n→ℝ) : ℝ := ∑i,m i*z i

def centeredValue (m0:ℝ)(m:Fin n→ℝ)(z:Fin n→ℝ) : Option (Fin n)→ℝ
  | none => -(leafMoment m z)/totalMass m0 m
  | some i => z i-(leafMoment m z)/totalMass m0 m

/-- Exact constants-quotient mass in leaf-root differences. -/
def quotientMass (m0:ℝ)(m:Fin n→ℝ)(z:Fin n→ℝ) : ℝ :=
  leafMass m z-(leafMoment m z)^2/totalMass m0 m

def quotientEnergy (κ:Fin n→ℝ)(z:Fin n→ℝ) : ℝ := ∑i,κ i*(z i)^2

lemma totalMass_pos (m0:ℝ)(m:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i) :
    0 < totalMass m0 m := add_pos_of_pos_of_nonneg h0 (sum_nonneg fun i _=>hm i)

lemma leafFraction_nonneg (m0:ℝ)(m:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i) :
    0 ≤ leafFraction m0 m :=
  div_nonneg (sum_nonneg fun i _=>hm i) (totalMass_pos m0 m h0 hm).le

lemma leafFraction_lt_one (m0:ℝ)(m:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i) :
    leafFraction m0 m < 1 := by
  rw [leafFraction,div_lt_one (totalMass_pos m0 m h0 hm)]
  unfold totalMass
  linarith

lemma centeredValue_difference (m0:ℝ)(m:Fin n→ℝ)(z:Fin n→ℝ)(i:Fin n) :
    centeredValue m0 m z (some i)-centeredValue m0 m z none=z i := by
  simp only [centeredValue];ring

lemma centeredValue_energy (m0:ℝ)(m κ z:Fin n→ℝ) :
    starEnergy κ (centeredValue m0 m z)=quotientEnergy κ z := by
  simp only [starEnergy,centeredValue_difference,quotientEnergy]

lemma centeredValue_mean (m0:ℝ)(m z:Fin n→ℝ)(hM:totalMass m0 m≠0) :
    m0*centeredValue m0 m z none+∑i,m i*centeredValue m0 m z (some i)=0 := by
  simp only [centeredValue,mul_sub,sum_sub_distrib,←sum_mul]
  dsimp [leafMoment,totalMass] at hM ⊢
  field_simp
  ring

lemma centeredValue_mass (m0:ℝ)(m z:Fin n→ℝ)(hM:totalMass m0 m≠0) :
    starMass m0 m (centeredValue m0 m z)=quotientMass m0 m z := by
  have he:∑i,m i*(z i-leafMoment m z/totalMass m0 m)^2=
      leafMass m z-2*(leafMoment m z/totalMass m0 m)*leafMoment m z+
        (leafMoment m z/totalMass m0 m)^2*(∑i,m i) := by
    simp only [leafMass,leafMoment,mul_sum,←sum_mul,←sum_sub_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  simp only [starMass,centeredValue,he,quotientMass]
  field_simp
  dsimp [totalMass]
  ring

/-- Adding any constant to the centered representative increases its physical
mass by exactly totalMass*c^2. This proves that quotientMass is the genuine
minimum over the entire constant orbit, rather than a replacement model. -/
lemma starMass_add_constant (m0:ℝ)(m:Fin n→ℝ)(a:Option (Fin n)→ℝ)(c:ℝ) :
    starMass m0 m (fun v=>a v+c)=starMass m0 m a+
      2*c*(m0*a none+∑i,m i*a (some i))+totalMass m0 m*c^2 := by
  simp only [starMass,totalMass,add_mul,mul_sum,←sum_add_distrib,←sum_mul]
  ring_nf
  simp only [sum_add_distrib,sum_mul,mul_sum]
  ring

lemma centeredValue_mass_minimal (m0:ℝ)(m z:Fin n→ℝ)(h0:0 < m0)(hm:∀i,0 ≤ m i)(c:ℝ) :
    quotientMass m0 m z ≤ starMass m0 m (fun v=>centeredValue m0 m z v+c) := by
  have hM:=totalMass_pos m0 m h0 hm
  rw [starMass_add_constant,centeredValue_mean m0 m z hM.ne',centeredValue_mass m0 m z hM.ne']
  nlinarith [mul_nonneg hM.le (sq_nonneg c)]

end WP.V5.Spectral.SupercriticalStar
