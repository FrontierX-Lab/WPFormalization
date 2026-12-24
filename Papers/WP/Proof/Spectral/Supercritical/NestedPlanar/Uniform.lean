import Papers.WP.Proof.Spectral.Supercritical.NestedPlanar.Weights

/-! A single old marked-coefficient threshold controls every original
nested cusp allocation, including the maximal allocation a+b=n. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Stage1.NestedPlanar
open WP WP.RandomGeometry WP.V5.DenseGeometry

/-- The original nested two-waist volume prefactor has its exact x^2 gain
after the root coefficient estimate. Nothing is divided by a limiting x. -/
theorem actual_nested_prefactor_upper (P:PsiTheory):
    ∃A:ℝ,0<A ∧∀g n:ℕ,2≤g→
      A≤ min (2*(g:ℝ)-1) ((n-1:ℕ):ℝ)→
      ∀a b:ℕ,1≤a→2≤b→a+b≤n→
      let x:=primitiveSaddleX g n
      nestedPlanarPrefactor P g n a b≤
        (3*(n:ℝ)*x^2/(4*physicalP^2))*((a:ℝ)+1)*
          generalPlanarTypeWeight P (a+1) x*generalPlanarTypeWeight P b x:=by
  obtain ⟨A,hA,hbound⟩:=primitive_coefficient_ratio P
  refine ⟨A,hA,?_⟩
  intro g n hg hsize a b ha hb hab
  dsimp only
  have hroot:=hbound g n (by omega) hsize
  have hr:=hroot.2.2 (a+b-1) (by omega)
  rw [show n-1-(a+b-1)=n-(a+b) by omega] at hr
  have hVa:0≤volumeModel P 0 (a+2):=
    (diagonal_volume_pos_nonempty P 0 (a+2) (by omega) (by unfold Stable;omega)).le
  have hVb:0≤volumeModel P 0 (b+1):=
    (diagonal_volume_pos_nonempty P 0 (b+1) (by omega) (by unfold Stable;omega)).le
  have hP:0<physicalP:=by unfold physicalP;positivity
  have hc:0≤(n:ℝ)*volumeModel P 0 (a+2)*volumeModel P 0 (b+1)/
      ((a.factorial:ℝ)*(b.factorial:ℝ)*physicalP^(a+b-1)):=by positivity
  rw [nested_prefactor_coefficient_identity P g n a b hg ha hb hab]
  calc
    _≤((n:ℝ)*volumeModel P 0 (a+2)*volumeModel P 0 (b+1)/
        ((a.factorial:ℝ)*(b.factorial:ℝ)*physicalP^(a+b-1)))*(3*(primitiveSaddleX g n)^(a+b-1)):=
      mul_le_mul_of_nonneg_left hr hc
    _=3*((n:ℝ)*volumeModel P 0 (a+2)*volumeModel P 0 (b+1)/
        ((a.factorial:ℝ)*(b.factorial:ℝ)*physicalP^(a+b-1))*(primitiveSaddleX g n)^(a+b-1)):=by ring
    _=3*(((n:ℝ)*(primitiveSaddleX g n)^2/(4*physicalP^2))*((a:ℝ)+1)*
        generalPlanarTypeWeight P (a+1) (primitiveSaddleX g n)*
          generalPlanarTypeWeight P b (primitiveSaddleX g n)):=by
      rw [nested_weight_product_identity P n a b ha hb _ hroot.1.1]
    _=_:=by ring

end WP.V5.Stage1.NestedPlanar
