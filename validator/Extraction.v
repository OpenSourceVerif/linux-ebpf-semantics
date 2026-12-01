Require Import Coq.extraction.Extraction.
Require Import ExtrOcamlBasic.
Require Import ExtrOcamlNativeString.

Require Import compcert.lib.Integers.
Require Import compcert.common.Values.
Require Import compcert.common.Memory.
Require Import bpf.semantics.ebpfBinSem.
Require Import bpf.semantics.ebpfHelper.
Require Import bpf.validator.Validation.

Extraction Language OCaml.

Extract Constant Archi.ptr64 => "true".
Extract Constant Archi.big_endian => "false".

Extraction Blacklist List String Int.

Extract Inlined Constant force_eval => "(fun a b -> let _ = a in b)".
Extract Constant debug_fail_common => "Debug_hooks.fail_common".
Extract Constant debug_fail_exec => "Debug_hooks.fail_exec".
Extract Constant debug_fail_decode => "Debug_hooks.fail_decode".
Extract Constant debug_fail_decode_oob => "Debug_hooks.fail_decode_oob".

Extraction "validator/validation.ml" semantics_validation
  semantics_validation_with_helper_check find_helper find_map_operation
  map_helper_spec helper_pre_holds helper_post_holds Mem.storebytes.
