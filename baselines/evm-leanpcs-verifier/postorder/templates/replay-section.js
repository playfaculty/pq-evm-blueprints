        const recovered = foldQueried(indices, depth, i => hashes[i], () => {
          if (sp + 32 > sibs.length) fail('0e');
          const hash = sibs.subarray(sp, sp+32);
          sp += 32;
          return hash;
        }, (left,right) => keccak(left,right));
        if (sp !== sibs.length || !recovered.equals(root)) fail('0e');
