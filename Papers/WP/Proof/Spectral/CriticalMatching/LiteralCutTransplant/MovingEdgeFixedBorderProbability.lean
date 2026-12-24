import Papers.WP.Proof.Spectral.CriticalMatching.LiteralCutTransplant.MovingEdgeFixedBorderClassical
import Papers.WP.Proof.Critical.MovingEdgeWitnessRate

/-! Markov's inequality for the actual fixed-positive WP ensemble of (K.11).
All geometric witnesses come from the original bad event. The only
conditional input is the registered classical fixed-border WP source. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w z

namespace WP.V5.Stage1.LiteralCutTransplant

open Set MeasureTheory Filter WP WP.External WP.RandomGeometry
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortActualCutRealizationGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Critical.DisjointPants WP.V5.Stage1.TrueCutExpectation
open scoped Classical BigOperators ENNReal _root_.Topology

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {T : MulticurveTopology.{u,v,w,z} G H}
  (AC : AmbientCurveCompatibility A T) (Cuts : ActualCutRealizationData A T AC.complete_domain)
  {B0 : SourceBundle A AC.complete_domain}
  (W0 : ClassicalWPSource B0) (D : ClassicalBorderedSlices W0)
  {g n k : ℕ} (o : PantsStarOrbit T g n k) (hg : 2 ≤ g) (hn : 2*k ≤ n)
  (F : ClassicalFixedBorderPantsSource AC Cuts W0 D o hg hn)

private def badRelativeOrbits (g N ν k : ℕ) (hr : k ≤ N) (j : Fin k) : Finset (T.Orbit g N ν) :=
  Finset.univ.filter fun a => Nonempty (NumericBadRoot (T.cut a) 1) ∨
    cutOrbitHasFixedOldLeaf T a ⟨fun _ : Fin 1 => Fin.castLE hr j,fun i l _ => Subsingleton.elim i l⟩

/-- The actual rejected-event fibre at fixed positive old lengths and
physical twists. Its probability is evaluated in the original WP
complement and the original glued surface is used for the good test. -/
def fixedBorderBadPantsEvent (s : PositiveOldLengths k) (τ : MarkedTwists s)
    (S R : ℝ) (hs : ∀ i, s.val i ≤ S)
    (l : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface)) :
    Set (G.Moduli g (n-k) (markedComplementLengths hn s)) := {Y |
  let p := F.glue s τ Y
  let hLength (i : Fin k) : H.length (p.2.val i) ≤ S := ((F.physical s τ Y).1 i).trans_le (hs i)
  let p₀ := fixedBorderOrderedTuple o p (by omega) S hLength
  ∃ i, ¬ originalMovingPantsGood AC Cuts (by omega : 1 ≤ g) p.1 S (l p.1) R
    ⟨p₀.val.val i,p₀.val.property.2 i⟩}

private theorem fixedBorderBadPants_probability_le_integral
    (RG : MulticurveRestrictionGeometry G H T)
    (s : PositiveOldLengths k) (τ : MarkedTwists s)
    (S R : ℝ) (hS : 0 ≤ S) (hR : 0 ≤ R) (hs : ∀ i, s.val i ≤ S)
    (l : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface)) :
    let hr : k ≤ n-k := by omega
    let L := 4*(S+(2*R+1))
    markedComplementWP hn s (fixedBorderBadPantsEvent AC Cuts W0 D o hg hn F s τ S R hs l) ≤
      ∑ ν ∈ Finset.Icc (1:ℕ) 2, ∑ j : Fin k, ∑ a ∈ badRelativeOrbits (T:=T) g (n-k) ν k hr j,
        conditionalComplementOrbitIntegral T a hr s.val L := by
  dsimp only
  let hr : k ≤ n-k := by omega
  let L := 4*(S+(2*R+1))
  let M (ν : ℕ) (a : T.Orbit g (n-k) ν) (Y : G.Moduli g (n-k) (markedComplementLengths hn s)) :=
    fixedBorderOrbitSimplexCount AC Cuts o hn (F.glue s τ Y) a L
  let Z (ν : ℕ) (j : Fin k) (Y : G.Moduli g (n-k) (markedComplementLengths hn s)) :=
    ∑ a ∈ badRelativeOrbits (T:=T) g (n-k) ν k hr j, M ν a Y
  let V ν Y := ∑ j : Fin k, Z ν j Y
  let W Y := ∑ ν ∈ Finset.Icc (1:ℕ) 2, V ν Y
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hm (ν : ℕ) (a : T.Orbit g (n-k) ν) : Measurable (M ν a) := F.relative_measurable s τ a L
  have hZ (ν : ℕ) (j : Fin k) : Measurable (Z ν j) := Finset.measurable_sum _ (fun a _ => hm ν a)
  have hV (ν : ℕ) : Measurable (V ν) := Finset.measurable_sum _ (fun j _ => hZ ν j)
  have hW : Measurable W := Finset.measurable_sum _ (fun ν _ => hV ν)
  have hDom (Y : G.Moduli g (n-k) (markedComplementLengths hn s))
      (hBad : Y ∈ fixedBorderBadPantsEvent AC Cuts W0 D o hg hn F s τ S R hs l) : 1 ≤ W Y := by
    obtain ⟨ν,hν,a,j,hMarker,hCount⟩ := fixedBorderBadPants_pos_count AC Cuts o hn RG
      (F.glue s τ Y) (l (F.glue s τ Y).1) hg S R hS hR
      (fun i => ((F.physical s τ Y).1 i).trans_le (hs i)) hBad
    have hMem : a ∈ badRelativeOrbits (T:=T) g (n-k) ν k hr j := Finset.mem_filter.mpr ⟨by simp,hMarker⟩
    exact hCount.trans ((Finset.single_le_sum (f := fun a => M ν a Y) (fun _ _ => zero_le) hMem).trans
      ((Finset.single_le_sum (f := fun j => Z ν j Y) (fun _ _ => zero_le) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun ν => V ν Y) (fun _ _ => zero_le) hν)))
  refine (meas_le_lintegral₀ hW.aemeasurable hDom).trans_eq ?_
  change (∫⁻ Y, W Y ∂markedComplementWP hn s) = _
  unfold W
  rw [lintegral_finsetSum _ (fun ν _ => hV ν)]
  apply Finset.sum_congr rfl
  intro ν _
  unfold V
  rw [lintegral_finsetSum _ (fun j _ => hZ ν j)]
  apply Finset.sum_congr rfl
  intro j _
  unfold Z
  rw [lintegral_finsetSum _ (fun a _ => hm ν a)]
  exact Finset.sum_congr rfl (fun a _ => F.relative_integral s τ a L hL)

private theorem complete_bad_relative_orbit_integral_bound
    (MI : MirzakhaniIntegration G H T) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ → ℕ,
      (∀ᶠ g in atTop, 1 ≤ N g ∧ (N g:ℝ) ≤ Real.sqrt g) →
      ∀ᶠ g in atTop, ∀ (hr : k ≤ N g) (s : Fin k → ℝ) (S b : ℝ),
        0 ≤ S → 0 ≤ b → (∀ i, s i ∈ Icc 0 S) →
        (∑ ν ∈ Finset.Icc (1:ℕ) 2, ∑ j : Fin k, ∑ a ∈ badRelativeOrbits (T:=T) g (N g) ν k hr j,
          conditionalComplementOrbitIntegral T a hr s b) ≤
          ENNReal.ofReal (C * Real.exp (k*S/2+b) * (1+b)^4 * (g:ℝ)^(-1/2:ℝ)) := by
  obtain ⟨C₁,hC₁,h₁⟩ := moving_edge_conditional_numeric_bad_or_fixed_old_bound T MI k 1 (by decide) (by decide) 1
  obtain ⟨C₂,hC₂,h₂⟩ := moving_edge_conditional_numeric_bad_or_fixed_old_bound T MI k 2 (by decide) (by decide) 1
  refine ⟨(k+1)*(C₁+C₂),by positivity,?_⟩
  intro N hN
  have hN' : ∀ᶠ g in atTop, ((1+(N g-1):ℕ):ℝ) ≤ Real.sqrt g := by
    filter_upwards [hN] with g hg
    simpa only [show 1+(N g-1)=N g by omega] using hg.2
  filter_upwards [h₁ (fun g => N g-1) hN',h₂ (fun g => N g-1) hN',hN] with g h₁g h₂g hNg
  have hEq : 1+(N g-1)=N g := by omega
  rw [hEq] at h₁g h₂g
  intro hr s S b hS hb hs
  let A := Real.exp (k*S/2+b) * (1+b)^4 * (g:ℝ)^(-1/2:ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let J (ν : ℕ) (j : Fin k) := ∑ a ∈ badRelativeOrbits (T:=T) g (N g) ν k hr j,
    conditionalComplementOrbitIntegral T a hr s b
  have hIndex (j : Fin k) : (⟨fun _ : Fin 1 => j,fun i l _ => Subsingleton.elim i l⟩ : Fin 1 ↪ Fin k).trans
      (Fin.castLEEmb hr) = ⟨fun _ : Fin 1 => Fin.castLE hr j,fun i l _ => Subsingleton.elim i l⟩ := by
    apply Function.Embedding.ext
    intro i
    rfl
  have hB₁ (j : Fin k) : J 1 j ≤ ENNReal.ofReal (C₁*A) := by
    have h := h₁g hr (⟨fun _ : Fin 1 => j,fun i l _ => Subsingleton.elim i l⟩) s S b hS hb hs
    simpa only [hIndex,J,badRelativeOrbits,A,mul_assoc] using h
  have hB₂ (j : Fin k) : J 2 j ≤ ENNReal.ofReal (C₂*A) := by
    have h := h₂g hr (⟨fun _ : Fin 1 => j,fun i l _ => Subsingleton.elim i l⟩) s S b hS hb hs
    simpa only [hIndex,J,badRelativeOrbits,A,mul_assoc] using h
  have hI : Finset.Icc (1:ℕ) 2 = {1,2} := by decide
  change (∑ ν ∈ Finset.Icc (1:ℕ) 2, ∑ j, J ν j) ≤ _
  rw [hI,Finset.sum_insert (by decide : (1:ℕ) ∉ ({2}:Finset ℕ)),Finset.sum_singleton]
  calc
    _ ≤ (∑ _ : Fin k, ENNReal.ofReal (C₁*A)) + ∑ _ : Fin k, ENNReal.ofReal (C₂*A) :=
      add_le_add (Finset.sum_le_sum fun j _ => hB₁ j) (Finset.sum_le_sum fun j _ => hB₂ j)
    _ ≤ ENNReal.ofReal ((k+1)*(C₁+C₂)*A) := by
      rw [←Finset.sum_add_distrib,←ENNReal.ofReal_add (mul_nonneg hC₁.le hA) (mul_nonneg hC₂.le hA),
        ←add_mul,Finset.sum_const,Finset.card_univ,Fintype.card_fin, nsmul_eq_mul,
        ←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      rw [mul_assoc ((k:ℝ)+1)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (by linarith : (k:ℝ) ≤ (k:ℝ)+1) (mul_nonneg (add_pos hC₁ hC₂).le hA))
    _ = _ := by congr 1; dsimp only [A]; ring


/-- The bound in (K.11), uniformly over the ordered marked labels, all
fixed positive old lengths in the window and all physical gluing twists.
The constant is chosen before the admissible sequence of cusp counts. -/
theorem wp_fixed_positive_border_K11
    (RG : MulticurveRestrictionGeometry G H T) (MI : MirzakhaniIntegration G H T)
    (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ → ℕ,
      (∀ᶠ g in atTop, 2*k ≤ n g ∧ ((n g-k:ℕ):ℝ) ≤ Real.sqrt g) →
      ∀ᶠ g in atTop, ∀ (hg : 2 ≤ g) (hn : 2*k ≤ n g) (o : PantsStarOrbit T g (n g) k)
      (F : ClassicalFixedBorderPantsSource AC Cuts W0 D o hg hn)
      (s : PositiveOldLengths k) (τ : MarkedTwists s) (S R : ℝ),
        0 ≤ S → 0 ≤ R → ∀ hs : ∀ i, s.val i ≤ S,
        ∀ l : ∀ X : G.Moduli g (n g) (fun _ => 0),
          SL2Lift (sourceDeck (A.model g (n g) X).surface),
        markedComplementWP hn s (fixedBorderBadPantsEvent AC Cuts W0 D o hg hn F s τ S R hs l) ≤
          ENNReal.ofReal (C*Real.exp (C*(S+R+1))*(1+S+R)^C*(g:ℝ)^(-1/2:ℝ)) := by
  obtain ⟨A₀,hA₀,hNum⟩ := complete_bad_relative_orbit_integral_bound (T:=T) MI k
  let C := max ((8:ℝ)^4*A₀) (max ((k:ℝ)/2+8) 4)+1
  have hCA : (8:ℝ)^4*A₀ ≤ C := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hCK : (k:ℝ)/2+8 ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans
    (le_add_of_nonneg_right zero_le_one))
  have hC4 : 4 ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans
    (le_add_of_nonneg_right zero_le_one))
  have hC : 0 < C := by linarith
  refine ⟨C,hC,?_⟩
  intro n hN
  have hNc : ∀ᶠ g in atTop, 1≤n g-k ∧ ((n g-k:ℕ):ℝ)≤Real.sqrt g :=
    hN.mono (fun g h => ⟨by omega,h.2⟩)
  filter_upwards [hNum (fun g => n g-k) hNc] with g hNg
  intro hg hn o F s τ S R hS hR hs l
  let hr : k ≤ n g-k := by omega
  let L := 4*(S+(2*R+1))
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  have hss (i : Fin k) : s.val i ∈ Icc 0 S := ⟨(s.property i).le,hs i⟩
  have hRaw := (fixedBorderBadPants_probability_le_integral AC Cuts W0 D o hg hn F RG
    s τ S R hS hR hs l).trans (hNg hr s.val S L hS hL hss)
  refine hRaw.trans (ENNReal.ofReal_le_ofReal ?_)
  have hInt : (k:ℝ)*S/2+L ≤ C*(S+R+1) := by
    calc
      _ ≤ ((k:ℝ)/2+8)*(S+R+1) := by
        dsimp only [L]
        nlinarith [mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) hR, (Nat.cast_nonneg k : 0≤(k:ℝ))]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCK (by positivity)
  have hBase : 1 ≤ 1+S+R := by linarith
  have hPoly : (1+L)^4 ≤ (8:ℝ)^4*(1+S+R)^C := by
    calc
      _ ≤ (8*(1+S+R))^4 := by
        apply pow_le_pow_left₀ (by positivity)
        dsimp only [L]
        linarith
      _ = (8:ℝ)^4*(1+S+R)^(4:ℝ) := by rw [Real.rpow_ofNat, mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hBase hC4) (by positivity)
  have hExp := Real.exp_le_exp.mpr hInt
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg g) _)
  calc
    _ ≤ A₀*Real.exp (C*(S+R+1))*((8:ℝ)^4*(1+S+R)^C) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hExp hA₀.le) hPoly (by positivity) (by positivity)
    _ = ((8:ℝ)^4*A₀)*Real.exp (C*(S+R+1))*(1+S+R)^C := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCA (Real.exp_pos _).le) (by positivity)

/-- In the printed sublogarithmic regime, the same bound tends to zero.
The input radius here is the actual paper's `R' = R + ℓ + 1`. -/
theorem fixed_positive_border_K11_bound_tendsto_zero
    (S R width : ℕ → ℝ) (C : ℝ) (hC : 0<C)
    (hNonneg : ∀ᶠ g in atTop, 0≤S g ∧ 0≤R g ∧ 0≤width g)
    (hS : Tendsto (fun g => S g / Real.log (g:ℝ)) atTop (𝓝 0))
    (hR : Tendsto (fun g => R g / Real.log (g:ℝ)) atTop (𝓝 0))
    (hWidth : Tendsto (fun g => width g / Real.log (g:ℝ)) atTop (𝓝 0)) :
    Tendsto (fun g : ℕ => ENNReal.ofReal (let R' := R g+width g+1
      C*Real.exp (C*(S g+R'+1))*(1+S g+R')^C*(g:ℝ)^(-(1/2:ℝ)))) atTop (𝓝 0) := by
  have h := WP.V5.Stage1.MovingEdgeWitnessFactors.moving_edge_witness_error_tendsto_zero
    S R width C hC hNonneg hS hR hWidth
  simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h

end WP.V5.Stage1.LiteralCutTransplant
