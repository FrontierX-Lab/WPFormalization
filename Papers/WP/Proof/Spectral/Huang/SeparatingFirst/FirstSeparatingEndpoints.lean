import Papers.WP.Proof.Spectral.Huang.SeparatingKernel.SeparatingKernelPrefix

noncomputable section
namespace WP.V5.Spectral.SeparatingFirstProof
open WP WP.V5.Spectral.RetainedProof

/-- Literal small genus1 endpoint, with no cusp on the small component. -/
def firstHandleEndpoint (R:ℕ)(hR:1 ≤ R) : SmallSeparatingEndpoint R :=
  ⟨(⟨1,by omega⟩,⟨0,by omega⟩),by norm_num,by dsimp only;omega⟩

/-- Literal small genus0 endpoint, with two labelled intrinsic cusps. -/
def firstPantsEndpoint (R:ℕ)(hR:1 ≤ R) : SmallSeparatingEndpoint R :=
  ⟨(⟨0,by omega⟩,⟨2,by omega⟩),by norm_num,by dsimp only;omega⟩

lemma first_endpoints_ne (R:ℕ)(hR:1 ≤ R) :
    firstHandleEndpoint R hR≠firstPantsEndpoint R hR := by
  intro h
  have hh := congrArg (fun e:SmallSeparatingEndpoint R=>(e.val.1:ℕ)) h
  change (1:ℕ)=0 at hh
  omega

/-- All genuinely stable first-order small endpoints, including the lower
cusp boundary; no large-component or genus hypothesis is inserted. -/
lemma first_endpoint_cases {R:ℕ}(hR:1 ≤ R)(e:SmallSeparatingEndpoint R)
    (hd:2*(e.val.1:ℕ)+(e.val.2:ℕ)-1 ≤ 1) :
    e=firstHandleEndpoint R hR ∨ e=firstPantsEndpoint R hR := by
  have hs:=e.property.1
  have hh : ((e.val.1:ℕ)=1 ∧ (e.val.2:ℕ)=0) ∨
      ((e.val.1:ℕ)=0 ∧ (e.val.2:ℕ)=2) := by omega
  rcases hh with ⟨h,a⟩|⟨h,a⟩
  · left;apply Subtype.ext;apply Prod.ext <;> apply Fin.ext
    · exact h
    · exact a
  · right;apply Subtype.ext;apply Prod.ext <;> apply Fin.ext
    · exact h
    · exact a

end WP.V5.Spectral.SeparatingFirstProof
