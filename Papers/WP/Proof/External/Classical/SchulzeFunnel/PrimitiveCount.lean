import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.Targets
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.OriginalUniformPrimitiveCount

/-! EXACT independently approved ordinary source leaf. Root approval
07f669009af1a622f1fd857d6cbd3403ca110c4d7fede0e07e41faf7171a645d.
Schulze3.18/3.21/1.9 on the SAME proved reflection family, respectively.
No beta, eta, actual Laplace, mean or count-law result is assumed. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.SchulzePrior
open WP.V5.Spectral.SchulzeExact

theorem local_primitive_count : LocalPrimitiveCountTarget :=
  uniform_original_primitive_count

end WP.V5.Spectral.SchulzePrior
