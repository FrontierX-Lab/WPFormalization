import Papers.WP.Proof.Spectral.Huang.Classical.NonseparatingVolumeClassical

noncomputable section
universe u v
namespace WP.V5.Spectral.RetainedProof
open WP WP.External WP.HigherOrder Finset Filter Real
open scoped Topology

lemma nonseparating_scale_tendsto : Tendsto (fun i:ℕ=>((i+3:ℕ):ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun i=>by exact_mod_cast Nat.le_add_right i 3)
    (tendsto_natCast_atTop_atTop (R:=ℝ))

lemma nonseparating_expansion_to_inverse {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P)
    (u:ℕ→ℕ→ℝ→ℝ)(C n:ℕ)(x:ℝ)(hx:0 ≤ x)
    (h0:u n 0 x=simpleLeadingKernel x)
    (hexp:∀(g R:ℕ),((C*(R+1):ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
      |huangNonseparatingKernel G g n x-simpleLeadingKernel x-∑j∈Icc 1 R,u n j x/(g:ℝ)^j| ≤
        (n+1:ℝ)^(R+1)/(g:ℝ)^(R+1)*((C*(R+1):ℕ):ℝ)^(C*(R+1))*(1+x)^(2*R+2)*exp x) :
    HasInversePowerExpansion (fun i=>huangNonseparatingKernel G (i+3) n x)
      (fun i=>((i+3:ℕ):ℝ)) (fun j=>u n j x) := by
  intro K
  let threshold:ℝ:=((C*(K+1):ℕ):ℝ)^C*(n+1:ℝ)
  let E:ℝ:=(n+1:ℝ)^(K+1)*((C*(K+1):ℕ):ℝ)^(C*(K+1))*(1+x)^(2*K+2)*exp x
  have hE:0 ≤ E:=by dsimp [E];positivity
  obtain ⟨N,hN⟩:=exists_nat_gt threshold
  refine ⟨E+1,by positivity,N,?_⟩
  intro i hi
  have hscale:0<((i+3:ℕ):ℝ):=by positivity
  have hiR:(N:ℝ) ≤ i:=by exact_mod_cast hi
  have hthreshold:threshold ≤ ((i+3:ℕ):ℝ):=by push_cast;linarith
  have hh:=hexp (i+3) K hthreshold
  have hs:range (K+1)=insert 0 (Icc 1 K):=by ext j;simp only [mem_range,mem_insert,mem_Icc];omega
  refine ⟨hscale,?_⟩
  rw [hs,sum_insert (by simp),pow_zero,div_one]
  dsimp only
  rw [h0]
  calc
    _ = |huangNonseparatingKernel G (i+3) n x-simpleLeadingKernel x-
        ∑j∈Icc 1 K,u n j x/((i+3:ℕ):ℝ)^j|:=by congr 1;ring
    _ ≤ E/((i+3:ℕ):ℝ)^(K+1):=by convert hh using 1;dsimp [E];ring
    _ ≤ _:=div_le_div_of_nonneg_right (by linarith) (pow_pos hscale _).le

/-- The actual inverse-genus family is identified by the already proved generic
asymptotic uniqueness/limit bridge, not by an admitted kappa identification. -/
theorem classical_nonseparating_local_volume {P:PsiTheory}(G:WeilPeterssonGeometry.{u,v} P) :
    ∃C:ℕ,8 ≤ C ∧
      (∀(g n R:ℕ)(x:ℝ),0 ≤ x → ((C*(R+1):ℕ):ℝ)^C*(n+1:ℝ) ≤ g →
        |huangNonseparatingKernel G g n x-simpleLeadingKernel x-
          ∑j∈Icc 1 R,nonseparatingVolumeCoefficient G n j x/(g:ℝ)^j| ≤
          (n+1:ℝ)^(R+1)/(g:ℝ)^(R+1)*((C*(R+1):ℕ):ℝ)^(C*(R+1))*
            (1+x)^(2*R+2)*exp x) ∧
      ∀(n j:ℕ),1 ≤ j → ∀x:ℝ,0 ≤ x →
        |nonseparatingVolumeCoefficient G n j x| ≤
          ((C*(j+1)*(n+1):ℕ):ℝ)^(C*(j+1))*(1+x)^(C*(j+1))*exp x := by
  obtain ⟨u,C,hC,h0,hexp,hgrowth⟩:=original_nonseparating_volume_exists G
  have hident (n:ℕ)(x:ℝ)(hx:0 ≤ x)(j:ℕ) : nonseparatingVolumeCoefficient G n j x=u n j x:=by
    unfold nonseparatingVolumeCoefficient
    rw [inverseLimitCoefficient_eq_of_expansion _ _ _ nonseparating_scale_tendsto
      (nonseparating_expansion_to_inverse G u C n x hx (h0 n x hx) (fun g R=>hexp g n R x hx))]
  refine ⟨C,hC,?_,?_⟩
  · intro g n R x hx hdom
    simp_rw [hident n x hx]
    exact hexp g n R x hx hdom
  · intro n j hj x hx
    rw [hident n x hx j]
    exact hgrowth n j hj x hx

end WP.V5.Spectral.RetainedProof
