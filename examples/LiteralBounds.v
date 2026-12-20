Require Import Reals ZArith.
Require Coq.extraction.Extraction.
Open Scope Z_scope.
Definition literal_z_max(x:Z):Z:=x+4611686018427387903.
Definition literal_z_min_symmetric(x:Z):Z:=x-4611686018427387903.
Definition literal_z_over(x:Z):Z:=x+4611686018427387904.
Definition literal_z_under(x:Z):Z:=x-4611686018427387904.
Open Scope R_scope.
Definition literal_real_max(x:R):R:=x+4611686018427387903.
Definition literal_real_over(x:R):R:=x+5322786203326800896.
Definition literal_real_den_over(x:R):R:=x+1/9223372036854775808.
Definition literal_real_binary_integer(x:R):R:=x+5198033401686329*2^10.
Definition literal_real_binary_den(x:R):R:=x+1/(2^63).
Extraction Language JSON.
Extraction "literal_bounds.json" literal_z_max literal_z_min_symmetric literal_z_over literal_z_under
 literal_real_max literal_real_over literal_real_den_over literal_real_binary_integer literal_real_binary_den.
